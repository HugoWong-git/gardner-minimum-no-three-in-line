(* A cap uses each line at most twice. Sum the pointwise inequality. *)
From Coq Require Import List ZArith Lia Bool.
Require Import LargeGrid Finite Charges Totals.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Definition line_form (f:point->Z) :=
  forall a b c, f a = f b -> f a = f c -> area a b c=0.
Definition pop (s:list point) (pred:point->bool) := z (length (filter pred s)).
Lemma pop_sum s f : total s (fun p=>bit (f p)) = pop s f.
Proof.
  unfold pop. induction s as [|a r IH]; cbn [total filter]; [reflexivity|].
  unfold bit at 1. destruct (f a); cbn [length]; lia.
Qed.

Lemma line_capacity n s f t :
  legal n s -> line_form f -> pop s (fun p=>f p =? t)<=2.
Proof.
  intros [ND [L H]] F. unfold pop.
  remember (filter (fun p=>f p =? t) s) as a.
  assert (I : forall p, In p a -> In p s /\ f p=t).
  { intros p P. rewrite Heqa,filter_In in P. now rewrite Z.eqb_eq in P. }
  assert (D : NoDup a) by (rewrite Heqa;now apply NoDup_filter).
  destruct a as [|u [|v [|w tail]]]; cbn [length]; try lia.
  destruct (I u (or_introl eq_refl)) as [U A].
  destruct (I v (or_intror (or_introl eq_refl))) as [V B].
  destruct (I w (or_intror (or_intror (or_introl eq_refl)))) as [W C].
  inversion D as [|? ? Du D']; subst.
  inversion D' as [|? ? Dv D'']; subst.
  exfalso. apply (H u v w U V W).
  - intros ->. apply Du. now left.
  - intros ->. apply Du. now right;left.
  - intros ->. apply Dv. now left.
  - apply F;congruence.
Qed.

Lemma weighted_family n s f w levels0 :
  legal n s -> line_form f -> (forall t,0<=w t) ->
  (forall p, inside n p -> In (f p) levels0) ->
  total s (fun p=>w (f p)) <= 2*total levels0 w.
Proof.
  intros L F P G. pose proof L as [_ [I _]].
  transitivity (total s (fun p => total levels0
     (fun t=>w t * bit (f p =? t)))).
  - apply sum_le. intros p H.
    replace (w (f p)) with (w (f p)*bit (f p =? f p)) at 1 by
      (rewrite Z.eqb_refl;change (w (f p)*1=w (f p));ring).
    apply (sum_at levels0 (fun t=>w t*bit (f p =? t)) (f p) (G p (I p H))).
    intros i _. specialize (P i). unfold bit. destruct (f p=?i);lia.
  - rewrite sum_swap, <- sum_mul. apply sum_le. intros t _.
    rewrite sum_mul,pop_sum.
    pose proof (line_capacity _ _ _ t L F). specialize (P t). nia.
Qed.

Definition even_points (p:point) := m2 (fst p) && m2 (snd p).
Definition fourth_points (p:point) := m4 (fst p) && m4 (snd p).
Definition sum_line n (p:point) := fst p+snd p-4*n.
Definition diff_line (p:point) := fst p-snd p.

Theorem packing n s :
   (0<n)%nat -> legal (4*n) s ->
   3*z (length s) + 8*pop s even_points + 8*pop s fourth_points <= 61*z n.
Proof.
  intros N L.
  assert (FX:line_form fst).
  { intros a b c A B. unfold area. rewrite A in B. rewrite A,B. ring. }
  assert (FY:line_form snd).
  { intros a b c A B. unfold area. rewrite A in B. rewrite A,B. ring. }
  assert (FS:line_form (sum_line (z n))).
  { intros a b c A B. unfold sum_line in *. unfold area.
    replace (fst a) with (fst c+snd c-snd a) by lia.
    replace (fst b) with (fst c+snd c-snd b) by lia. ring. }
  assert (FD:line_form diff_line).
  { intros a b c A B. unfold diff_line in *. unfold area.
    replace (fst a) with (fst c-snd c+snd a) by lia.
    replace (fst b) with (fst c-snd c+snd b) by lia. ring. }
  assert (AN : forall t, 0<=axis (z n) t) by (intro;apply axis_pos;lia).
  assert (DN : forall t, 0<=diagonal (z n) t) by (intro;apply diag_pos;lia).
  pose proof (weighted_family _ _ _ _ (levels (4*n)) L FX AN
    ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as X.
  pose proof (weighted_family _ _ _ _ (levels (4*n)) L FY AN
    ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as Y.
  pose proof (weighted_family _ _ _ _ (span (4*n)) L FS DN
    ltac:(intros p H;apply span_ok;unfold sum_line,inside in *;lia)) as S.
  pose proof (weighted_family _ _ _ _ (span (4*n)) L FD DN
    ltac:(intros p H;apply span_ok;unfold diff_line,inside in *;lia)) as D.
  assert (H: total s (fun p=>2*z n * reward (fst p) (snd p)) <=
     total s (fun p=>axis (z n) (fst p)+axis (z n) (snd p)+
        diagonal (z n) (sum_line (z n) p)+diagonal (z n) (diff_line p))).
  { apply sum_le. intros p I.
    pose proof (proj1 (proj2 L) p I) as G. unfold inside in G.
    apply pointwise;lia. }
  unfold reward in H. rewrite !sum_add in H.
  rewrite sum_mul, !sum_add, !sum_mul,sum_const,!pop_sum in H.
  rewrite sum_axis in X,Y.
  fold even_points fourth_points in H.
  pose proof (sum_diagonal n). nia.
Qed.
Print Assumptions packing.
