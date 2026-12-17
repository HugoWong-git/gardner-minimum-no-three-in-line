(* The integer recurrence and early rejections in the C++ search. *)
From Coq Require Import List Arith Lia Bool.
Require Import Grid Counting Paths Bounds Reduction Lines.
Import ListNotations.
Local Opaque h grid.

Definition limit s u := (2*u)/(s-1).
Fixpoint future t s u :=
  match t with
  | 0 => 0
  | S t' => let b := limit s u in b + future t' (S s) (Nat.min board_size (u+b))
  end.

Lemma limit_mono s u v : u<=v -> limit s u <= limit s v.
Proof. intros H. unfold limit. apply Nat.Div0.div_le_mono. lia. Qed.
Lemma future_mono t : forall s u v, u<=v -> future t s u <= future t s v.
Proof.
  induction t as [|t IH]; intros s u v H; cbn [future]; [lia|].
  pose proof (limit_mono s _ _ H). apply Nat.add_le_mono; [assumption|].
  apply IH. apply Nat.min_le_compat_l. lia.
Qed.
Lemma e_max s : e s <= board_size.
Proof.
  assert (L : e s <= total grid (fun _ => 1)).
  { unfold e. apply total_le. intros p _. unfold bit. destruct (once s p); lia. }
  rewrite total_const in L. change (e s <= board_size*1) in L. lia.
Qed.

Theorem step_inequalities key s x :
  2<=length s -> legal s -> step key s x ->
  delta s x <= limit (length s) (e s) /\
  e (x::s) <= Nat.min board_size (e s+delta s x) /\
  (S (length s))*delta s x <= 2*e (x::s).
Proof.
  intros Size L D. pose proof (proj1 (proj2 D)) as New.
  destruct (projected_step _ _ _ s D (proj1 L) (incl_refl s)) as [A B].
  rewrite (deletion_identity _ L) in A,B.
  rewrite (deletion_identity _ New) in B. split.
  - apply Nat.div_le_lower_bound; [lia|exact A].
  - split.
    + apply Nat.min_glb; [apply e_max|lia].
    + rewrite <- (deletion_identity _ New).
      change (length (x::s) * delta s x <= mass (x::s) (x::s)).
      rewrite <- total_const. apply total_le. intros i I.
      pose proof (proj2 (proj2 D) i I) as C. unfold earlier in C.
      assert (E : cost (x::s) x = delta s x).
      { unfold cost, delta. now rewrite drop_cons by exact (proj1 D). }
      lia.
Qed.

Theorem future_safe key s u t : walk key s u t ->
  2 <= length s -> forall fuel, t <= fuel ->
  h u <= h s + future fuel (length s) (e s).
Proof.
  intros W. induction W as [s L|s x u t L D W IH]; intros Size fuel T; [lia|].
  destruct fuel as [|fuel]; [lia|]. cbn [future].
  destruct (step_inequalities _ _ _ Size L D) as [G [V _]].
  specialize (IH ltac:(cbn [length];lia) fuel ltac:(lia)).
  cbn [length] in IH.
  assert (M : e (x::s) <= Nat.min board_size (e s + limit (length s) (e s))).
  { eapply Nat.le_trans; [exact V|]. apply Nat.min_le_compat_l. lia. }
  pose proof (future_mono fuel (S (length s)) _ _ M).
  unfold delta in G. lia.
Qed.

Definition enough K s := board_size-K <= h s + future (K-length s) (length s) (e s).
Definition can_gain K s g :=
  board_size-K <= h s+g+future (K-S (length s)) (S (length s)) (Nat.min board_size (e s+g)).
Definition integer_ok K s x :=
  delta s x <= limit (length s) (e s) /\
  can_gain K s (delta s x) /\ enough K (x::s) /\
  S (length s) * delta s x <= 2*e (x::s).

Lemma gain_mono K s g g' : g <= g' -> can_gain K s g -> can_gain K s g'.
Proof.
  intros A B. unfold can_gain in *.
  eapply Nat.le_trans; [exact B|]. apply Nat.add_le_mono; [lia|].
  apply future_mono. apply Nat.min_le_compat_l. lia.
Qed.

Theorem enough_safe K key s u t : walk key s u t -> 2 <= length s ->
  complete u -> length u <= K -> enough K s.
Proof.
  intros W M C L. pose proof (walk_len _ _ _ _ W).
  pose proof (complete_count _ C). unfold enough.
  eapply Nat.le_trans; [|apply (future_safe _ _ _ _ W M (K-length s)); lia]. lia.
Qed.

Theorem integer_safe K key s x u t :
  walk key (x::s) u t -> 2<=length s -> legal s -> step key s x ->
  complete u -> length u<=K -> integer_ok K s x.
Proof.
  intros W M L D C Sze.
  destruct (step_inequalities _ _ _ M L D) as [G [V B]].
  pose proof (enough_safe _ _ _ _ _ W ltac:(cbn [length];lia) C Sze) as E.
  unfold integer_ok. split; [exact G|]. split; [|auto].
  unfold can_gain. unfold enough in E. cbn [length] in E.
  eapply Nat.le_trans; [exact E|]. apply Nat.add_le_mono.
  - unfold delta. lia.
  - now apply future_mono.
Qed.
Print Assumptions step_inequalities.
Print Assumptions future_safe.
Print Assumptions integer_safe.
