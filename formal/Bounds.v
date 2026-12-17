(* Soundness of the two-sided integer gain test used by triangles.rs. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid Counting Paths.
Import ListNotations.
Local Opaque grid h hit.

Definition delta s x := h (x::s) - h s.

Lemma projected_step key s x R :
  step key s x -> NoDup R -> incl R s ->
  (length R-1)*delta s x <= mass s R /\
  mass (x::s) (x::R) <= mass s R + 2*delta s x.
Proof.
  intros [X [L C]] D I.
  assert (Y : ~ In x R) by (intro W; apply X; auto).
  assert (Cx : cost (x::s) x = delta s x).
  { unfold cost, delta. now rewrite drop_cons. }
  pose proof (old_loss_bound s x R D Y) as H. fold (delta s x) in H.
  assert (Min : length R * delta s x <= mass (x::s) R).
  { rewrite <- total_const. apply total_le. intros i V.
    specialize (C i (or_intror (I _ V))). unfold earlier in C. lia. }
  split.
  - nia.
  - change (cost (x::s) x + mass (x::s) R <= mass s R + 2*delta s x). lia.
Qed.

(* If the r tracked dots have total loss d, then after a step of
   gain g the r+1 tracked dots have total loss e at most d+2g. *)
Lemma arithmetic r t d e g a :
  2 <= r -> (r-1)*g <= d -> e <= d+2*g ->
  2*(r+1)*r*a <= t*(2*(r+1)+t-1)*e ->
  2*r*(r-1)*(g+a) <= S t*(2*r+S t-1)*d.
Proof.
  intros R A B C.
  set (J := t*(2*(r+1)+t-1)) in *.
  assert (D : (r-1)*e <= (r+1)*d) by nia.
  assert (E : 2*r*(r-1)*a <= J*d).
  { apply (proj2 (Nat.mul_le_mono_pos_l _ _ (r+1) ltac:(lia))).
    replace ((r+1)*(2*r*(r-1)*a)) with ((r-1)*(2*(r+1)*r*a)) by ring.
    eapply Nat.le_trans; [apply Nat.mul_le_mono_l; exact C|].
    replace ((r-1)*(J*e)) with (J*((r-1)*e)) by ring.
    replace ((r+1)*(J*d)) with (J*((r+1)*d)) by ring.
    apply Nat.mul_le_mono_l. exact D. }
  replace (S t*(2*r+S t-1)) with (2*r+J) by (unfold J; nia).
  pose proof (Nat.mul_le_mono_l _ _ (2*r) A). nia.
Qed.

Theorem projected_bound key s u t :
  walk key s u t ->
  forall R, NoDup R -> incl R s -> 2 <= length R ->
  2 * length R * (length R-1) * (h u - h s)
    <= t * (2 * length R + t - 1) * mass s R.
Proof.
  intros W. induction W as [s L|s x u t L D W IH]; intros R Nd I Len.
  - rewrite Nat.sub_diag, Nat.mul_0_r. lia.
  - destruct (projected_step key s x R D Nd I) as [A B].
    assert (N : NoDup (x::R)).
    { constructor; [intros H; apply (proj1 D); auto|assumption]. }
    assert (IR : incl (x::R) (x::s)).
    { apply incl_cons; [now left|now apply incl_tl]. }
    specialize (IH (x::R) N IR ltac:(cbn [length]; lia)).
    pose proof (h_le _ _ (walk_incl _ _ _ _ W)) as HU.
    pose proof (h_le _ _ (incl_tl x (incl_refl s))) as HS.
    replace (h u - h s) with (delta s x + (h u - h (x::s))) by
        (unfold delta; lia).
    apply (arithmetic _ _ _ _ _ _ Len A B).
    replace (length R+1) with (length (x::R)) by (cbn [length]; lia).
    replace (length (x::R)-1) with (length R) in IH by (cbn [length]; lia).
    exact IH.
Qed.

(* The final budget K may exceed the size of a proposed solution. *)
Definition window K s x : Prop :=
  forall R, NoDup R -> incl R s -> 2 <= length R ->
  let r := length R in
  let q := r + (K-length s) in
  let g := delta s x in
  (r-1)*g <= mass s R /\
  2*(r+1)*r*(board_size-K-h s) <=
    (q*(q-1)-(r+1)*r)*mass s R + 2*q*(q-1)*g.

Lemma window_arith r q d e g a t m :
  2 <= r -> r+1+t <= q -> m <= g+a -> e <= d+2*g ->
  2*(r+1)*r*a <= t*(2*(r+1)+t-1)*e ->
  2*(r+1)*r*m <= (q*(q-1)-(r+1)*r)*d + 2*q*(q-1)*g.
Proof.
  intros R T M B C.
  set (J := q*(q-1)-(r+1)*r).
  assert (H : t*(2*(r+1)+t-1) <= J) by (unfold J; nia).
  assert (Q : q*(q-1) = (r+1)*r + J) by (unfold J; nia).
  assert (E : 2*(r+1)*r*a <= J*(d+2*g)).
  { eapply Nat.le_trans; [exact C|now apply Nat.mul_le_mono]. }
  eapply Nat.le_trans; [exact (Nat.mul_le_mono_l _ _ (2*(r+1)*r) M)|].
  replace (2*q*(q-1)*g) with (2*(q*(q-1))*g) by ring.
  rewrite Q. nia.
Qed.

Theorem safe_window key s x u t K :
  step key s x -> walk key (x::s) u t ->
  complete u -> length u <= K -> window K s x.
Proof.
  intros D W C Len R Nd I L. cbn zeta.
  destruct (projected_step key s x R D Nd I) as [A B].
  split; [exact A|].
  assert (N : NoDup (x::R)).
  { constructor; [intros H; apply (proj1 D); auto|assumption]. }
  assert (IR : incl (x::R) (x::s)).
  { apply incl_cons; [now left|now apply incl_tl]. }
  pose proof (projected_bound _ _ _ _ W _ N IR ltac:(cbn [length]; lia)) as H.
  pose proof (walk_len _ _ _ _ W) as V. cbn [length] in V.
  pose proof (complete_count _ C) as F.
  eapply (window_arith _ _ _ _ _ (h u - h (x::s)) t _ L).
  - lia.
  - unfold delta. lia.
  - exact B.
  - replace (length R+1) with (length (x::R)) by (cbn [length]; lia).
    replace (length (x::R)-1) with (length R) in H by (cbn [length]; lia).
    exact H.
Qed.

Print Assumptions projected_bound.
Print Assumptions safe_window.
