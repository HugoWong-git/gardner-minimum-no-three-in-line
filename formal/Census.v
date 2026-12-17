(* The coverage census asks for all legal sets of a given size K with at
   least B blocked, unselected sites. No maximality assumption is used.
   Every restriction in this file is safe under either deletion tie key. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry Square Lines
               IntegerBound Pairs Triangles.
Import ListNotations.
Local Opaque grid hit h e.

Definition viable K B s :=
  B <= h s + future (K-length s) (length s) (e s).
Definition permitted K B s x :=
  let m := length s in let g := delta s x in
  g <= limit m (e s) /\
  (S m)*g <= 2*e (x::s) /\
  B <= h s+g+future (K-S m) (S m) (Nat.min board_size (e s+g)) /\
  forall R, NoDup R -> incl R s -> 2 <= length R ->
    let r := length R in let q := r+(K-m) in
    (r-1)*g <= mass s R /\
    2*(r+1)*r*(B-h s) <=
      (q*(q-1)-(r+1)*r)*mass s R + 2*q*(q-1)*g.

Lemma viable_path key K B s u t :
  walk key s u t -> 2 <= length s -> length u = K -> B <= h u ->
  viable K B s.
Proof.
  intros W M A C. unfold viable. eapply Nat.le_trans; [exact C|].
  pose proof (walk_len _ _ _ _ W). apply (future_safe _ _ _ _ W M). lia.
Qed.

Lemma permitted_step key K B s x u t :
  legal s -> step key s x -> walk key (x::s) u t -> 2 <= length s ->
  length u = K -> B <= h u -> permitted K B s x.
Proof.
  intros L D W M A C.
  destruct (step_inequalities _ _ _ M L D) as [G [E F]].
  pose proof (viable_path _ _ _ _ _ _ W ltac:(cbn [length];lia) A C) as V.
  unfold permitted. cbn zeta. split; [exact G|]. split; [exact F|]. split.
  - unfold viable in V. cbn [length] in V.
    eapply Nat.le_trans; [exact V|]. apply Nat.add_le_mono.
    + unfold delta. lia.
    + now apply future_mono.
  - intros R Nd I Len. cbn zeta.
    destruct (projected_step _ _ _ _ D Nd I) as [R1 R2].
    split; [exact R1|].
    assert (N : NoDup (x::R)).
    { constructor; [intros H; apply (proj1 D);auto|assumption]. }
    assert (J : incl (x::R) (x::s)).
    { apply incl_cons; [now left|now apply incl_tl]. }
    pose proof (projected_bound _ _ _ _ W _ N J ltac:(cbn [length];lia)) as P.
    pose proof (walk_len _ _ _ _ W) as T. cbn [length] in T.
    eapply (window_arith _ _ _ _ _ (h u-h (x::s)) t _ Len).
    + lia.
    + unfold delta. lia.
    + exact R2.
    + replace (length R+1) with (length (x::R)) by (cbn [length];lia).
      replace (length (x::R)-1) with (length R) in P by (cbn [length];lia).
      exact P.
Qed.

(* Both bounds are imposed here. Each program is free to use only some
   of them, and so may visit more prefixes. *)
Inductive traced (key:nat->nat) (K B:nat) : list nat -> list nat -> Prop :=
| last_set : forall s, legal s -> length s = K -> B <= h s -> traced key K B s s
| include_dot : forall s x u, legal s -> step key s x -> viable K B s ->
    permitted K B s x -> traced key K B (x::s) u -> traced key K B s u.

Lemma traced_path key K B s u t :
  walk key s u t -> 2 <= length s -> length u = K -> B <= h u ->
  traced key K B s u.
Proof.
  intros W. induction W as [s L|s x u t L D W IH]; intros M A H.
  - now apply last_set.
  - apply (include_dot key K B s x u); try assumption.
    + exact (viable_path _ _ _ _ _ _ (add_dot _ _ _ _ _ L D W) M A H).
    + eapply permitted_step; eassumption.
    + apply IH; [cbn [length]; lia|assumption|assumption].
Qed.

Definition motion (f:nat->nat) :=
  f = (fun x => x) \/ exists j, j < 8 /\ f = image j.
Definition stable (bad:list nat->Prop) :=
  (forall s t, Permutation s t -> bad s -> bad t) /\
  (forall f s, motion f -> bad s -> bad (map f s)).
Definition invariant (key:nat->nat) :=
  forall f, motion f -> symmetry key f.

Lemma pair_invariant : invariant orbit_key.
Proof.
  intros f [->|[j [J ->]]]; [exact pair_identity|now apply pair_symmetry].
Qed.
Lemma triangle_invariant : invariant distance2.
Proof.
  intros f [->|[j [J ->]]]; [exact identity_symmetry|now apply square_symmetry].
Qed.

(* A use of bad is "absent from a list closed under all symmetries".
   It suffices to rule out bad endpoints on canonical traces. *)
Theorem census_reduction key rank m K B bad :
  invariant key -> stable bad -> 2 <= m -> m <= K ->
  (forall s, length s = m -> legal s ->
    (forall f, motion f -> forall v, Permutation (map f s) v -> rank s <= rank v) ->
    viable K B s -> forall v, traced key K B s v -> ~bad v) ->
  forall u, legal u -> length u = K -> B <= h u -> ~bad u.
Proof.
  intros Inv [Perm Map] M L Deny.
  assert (Reject : forall limit s u t,
      rank s < limit -> length s = m -> walk key s u t ->
      length u = K -> B <= h u -> bad u -> False).
  { induction limit as [|limit IH]; intros s u t Rank Len W Size Count Bad; [lia|].
    assert (Best : forall f, motion f ->
              forall v, Permutation (map f s) v -> rank s <= rank v).
    { intros f F v P. apply Nat.le_ngt. intro Less.
      pose proof (mapped_walk _ _ (Inv f F) _ _ _ W) as T.
      destruct (walk_reorder _ _ _ _ T _ P) as [u' [U W']].
      apply (IH v u' t); [lia| |exact W'| | |].
      - now rewrite <- (Permutation_length P), length_map.
      - now rewrite <- (Permutation_length U), length_map.
      - eapply Nat.le_trans; [|apply h_le, (perm_incl _ _ U)].
        rewrite (mapped_h _ _ (Inv f F)); [assumption|].
        assert (G : legal u).
        { clear - W. induction W;auto. }
        exact (proj1 (proj2 G)).
      - apply (Perm _ _ U). now apply Map. }
    pose proof (viable_path _ _ _ _ _ _ W ltac:(lia) Size Count) as V.
    refine (Deny s Len _ Best V u (traced_path _ _ _ _ _ _ W ltac:(lia) Size Count) Bad).
    inversion W; assumption. }
  intros u G Size H A.
  destruct (reach key m (K-m) u G ltac:(lia)) as [s [v [Len [P W]]]].
  apply (Reject (S (rank s)) s v (K-m)); try assumption; try lia.
  - now rewrite <- (Permutation_length P).
  - eapply Nat.le_trans; [exact H|apply h_le, (perm_incl _ _ P)].
  - now apply (Perm _ _ P).
Qed.
Print Assumptions census_reduction.
