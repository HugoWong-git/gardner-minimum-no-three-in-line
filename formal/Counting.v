(* The proof here uses only the existence of a covering pair. It does
   not require the assertion that distinct covering pairs are disjoint. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid.
Import ListNotations.
Local Opaque hit grid is_dot.

Fixpoint total (xs : list nat) (f : nat -> nat) : nat :=
  match xs with [] => 0 | x::rest => f x + total rest f end.

Lemma total_le xs f g :
  (forall i, In i xs -> f i <= g i) -> total xs f <= total xs g.
Proof.
  induction xs as [|x xs IH]; intros H; cbn [total]; [lia|].
  apply Nat.add_le_mono; [apply H; now left|].
  apply IH. intros i Hi. apply H. now right.
Qed.

Lemma total_ext xs f g :
  (forall i, In i xs -> f i = g i) -> total xs f = total xs g.
Proof.
  intros H. apply Nat.le_antisymm; apply total_le; intros i I;
    rewrite (H i I); apply Nat.le_refl.
Qed.

Lemma total_plus xs f g :
  total xs (fun i => f i + g i) = total xs f + total xs g.
Proof. induction xs; cbn [total]; lia. Qed.

Lemma total_const xs n : total xs (fun _ => n) = length xs * n.
Proof. induction xs; cbn [total length]; lia. Qed.

Lemma total_swap xs ys (f : nat -> nat -> nat) :
  total xs (fun x => total ys (f x)) =
  total ys (fun y => total xs (fun x => f x y)).
Proof.
  induction xs as [|x xs IH]; cbn [total].
  - rewrite total_const. lia.
  - rewrite total_plus, IH. reflexivity.
Qed.

Definition bit (b : bool) := if b then 1 else 0.
Definition h s := total grid (fun p => bit (hit s p)).
Definition drop i s := remove Nat.eq_dec i s.
Definition cost (s : list nat) i := h s - h (drop i s).
Definition mass s R := total R (cost s).
Definition loss s i p := bit (hit s p) - bit (hit (drop i s) p).
Definition gain x s p := bit (hit (x::s) p) - bit (hit s p).

Lemma hit_le s t p : incl s t -> bit (hit s p) <= bit (hit t p).
Proof.
  intros H. destruct (hit s p) eqn:E; [|apply Nat.le_0_l].
  rewrite (hit_mono s t p H E). auto.
Qed.
Lemma h_le s t : incl s t -> h s <= h t.
Proof. intros H. apply total_le. intros p _. apply hit_le. assumption. Qed.
Lemma drop_sub i s : incl (drop i s) s.
Proof. intros x H. apply in_remove in H. tauto. Qed.
Lemma drop_mono i s t : incl s t -> incl (drop i s) (drop i t).
Proof.
  intros H x E. apply in_remove in E as [A B]. apply in_in_remove; auto.
Qed.
Lemma drop_cons i s : ~ In i s -> drop i (i::s) = s.
Proof.
  intros H. unfold drop. cbn [remove].
  destruct (Nat.eq_dec i i); [apply notin_remove|contradiction]. assumption.
Qed.
Lemma cost_loss s i : cost s i = total grid (loss s i).
Proof.
  assert (E : h s = total grid (loss s i) + h (drop i s)).
  { unfold h. rewrite <- total_plus. apply total_ext. intros p _.
    pose proof (hit_le _ _ p (drop_sub i s)). unfold loss. lia. }
  unfold cost. lia.
Qed.
Lemma gain_h s x : h (x::s) = h s + total grid (gain x s).
Proof.
  unfold h. rewrite <- total_plus. apply total_ext. intros p _.
  pose proof (hit_le _ _ p (incl_tl x (incl_refl s))). unfold gain. lia.
Qed.

Lemma total_at_most_one R y f :
  NoDup R ->
  (forall i, In i R -> f i <= 1) ->
  (forall i, In i R -> i <> y -> f i = 0) ->
  total R f <= 1.
Proof.
  induction R as [|x R IH]; intros Nd H Z; cbn [total]; [lia|].
  apply NoDup_cons_iff in Nd as [N D].
  destruct (Nat.eq_dec x y) as [->|Ne].
  - assert (E : total R f = total R (fun _ => 0)).
    { apply total_ext. intros i I. apply Z; [now right|congruence]. }
    rewrite E, total_const. specialize (H y (or_introl eq_refl)). lia.
  - rewrite (Z x (or_introl eq_refl) Ne). cbn.
    apply IH; [assumption| |]; intros i I; [apply H|apply Z]; now right.
Qed.

Lemma fresh_site_bound s x R p :
  NoDup R -> ~ In x R ->
  hit s p = false -> hit (x::s) p = true ->
  total R (fun i => loss (x::s) i p) <= 1.
Proof.
  intros D X Old New. apply hit_spec in New as [a [b [A [B E]]]].
  assert (W : exists y, forall i, i <> x -> i <> y ->
                        hit (drop i (x::s)) p = true).
  { destruct A as [A|A]; destruct B as [B|B].
    - subst a b. apply edge_spec in E. tauto.
    - subst a. exists b. intros i I J. apply hit_spec. exists x,b.
      split; [apply in_in_remove; [congruence|now left]|].
      split; [apply in_in_remove; [congruence|now right]|assumption].
    - subst b. exists a. intros i I J. apply hit_spec. exists a,x.
      split; [apply in_in_remove; [congruence|now right]|].
      split; [apply in_in_remove; [congruence|now left]|assumption].
    - exfalso. assert (hit s p = true) by (apply hit_spec; exists a,b; auto).
      congruence. }
  destruct W as [y W]. apply (total_at_most_one R y); [assumption| |].
  - intros i _. unfold loss, bit. destruct (hit (x::s) p); lia.
  - intros i I Ne. unfold loss. rewrite (W i ltac:(congruence) Ne).
    unfold bit. destruct (hit (x::s) p); lia.
Qed.

Lemma site_bound s x R p :
  NoDup R -> ~ In x R ->
  total R (fun i => loss (x::s) i p) <=
  total R (fun i => loss s i p) + gain x s p.
Proof.
  intros D X. destruct (hit s p) eqn:Old.
  - apply Nat.le_trans with (m := total R (fun i => loss s i p)); [|lia].
    apply total_le. intros i _.
    pose proof (hit_le _ _ p (drop_mono i _ _ (incl_tl x (incl_refl s)))) as H.
    unfold loss. rewrite Old. unfold bit in *.
    destruct (hit (x::s) p); lia.
  - destruct (hit (x::s) p) eqn:New.
    + pose proof (fresh_site_bound s x R p D X Old New).
      unfold gain. rewrite Old,New. cbn [bit]. lia.
    + assert (E : total R (fun i => loss (x::s) i p) = total R (fun _ => 0)).
      { apply total_ext. intros i _. unfold loss. rewrite New. reflexivity. }
      rewrite E, total_const. lia.
Qed.

Lemma mass_sites s R :
  mass s R = total grid (fun p => total R (fun i => loss s i p)).
Proof.
  unfold mass. rewrite <- (total_swap R grid (loss s)).
  apply total_ext. intros i _. apply cost_loss.
Qed.

Theorem old_loss_bound s x R :
  NoDup R -> ~ In x R ->
  mass (x::s) R <= mass s R + (h (x::s) - h s).
Proof.
  intros D X. rewrite !mass_sites, gain_h.
  replace (h s + total grid (gain x s) - h s) with (total grid (gain x s)) by lia.
  rewrite <- total_plus. apply total_le. intros p _. apply site_bound; assumption.
Qed.

Local Transparent grid.
Lemma complete_count s : complete s -> h s + length s = board_size.
Proof.
  intros [[Nd [I L]] C].
  assert (W : Permutation s (filter (is_dot s) grid)).
  { apply NoDup_Permutation; [assumption| |].
    - apply NoDup_filter. unfold grid. apply seq_NoDup.
    - intros p. rewrite filter_In, dot_spec. split; [auto|tauto]. }
  assert (Z : forall v, length (filter (is_dot s) v) =
                         total v (fun p => bit (is_dot s p))).
  { induction v as [|x v IH]; [reflexivity|].
    cbn [filter total]. destruct (is_dot s x); cbn [length bit]; lia. }
  rewrite (Permutation_length W), Z. unfold h. rewrite <- total_plus.
  transitivity (total grid (fun _ => 1)).
  - apply total_ext. intros p Hp. destruct (C p Hp) as [InS|Covered].
    + rewrite (L p InS). apply dot_spec in InS. rewrite InS. reflexivity.
    + rewrite Covered. destruct (is_dot s p) eqn:E; [|reflexivity].
      apply dot_spec in E. rewrite (L p E) in Covered. discriminate.
  - rewrite total_const. unfold grid. rewrite length_seq. reflexivity.
Qed.
Print Assumptions old_loss_bound.
