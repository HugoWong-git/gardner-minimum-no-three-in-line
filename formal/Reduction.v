(* Reduction to a finite family of triangle searches. The final enumeration
   is a separate computation, not assumed here as an axiom. *)
From Coq Require Import List Arith Lia Bool ZArith Sorting.Permutation.
Require Import Grid Counting Paths Bounds.
Import ListNotations.
Local Opaque grid hit is_dot h.

Lemma coords_injective p q : X p = X q -> Y p = Y q -> p = q.
Proof.
  unfold X,Y. intros A B. apply Nat2Z.inj in A. apply Nat2Z.inj in B.
  pose proof (Nat.div_mod p board_side ltac:(lia)).
  pose proof (Nat.div_mod q board_side ltac:(lia)). lia.
Qed.

Lemma one_only a p : hit [a] p = false.
Proof.
  destruct (hit [a] p) eqn:H; [|reflexivity].
  apply hit_spec in H as [u [v [U [V E]]]]. apply edge_spec in E.
  simpl in U,V. destruct U as [->|[]], V as [->|[]]. tauto.
Qed.

Lemma two_on_line a b p : complete [a;b] -> In p grid -> area p a b = 0%Z.
Proof.
  intros [_ C] H. destruct (C p H) as [I|I].
  - simpl in I. destruct I as [->|[->|[]]]; unfold area; ring.
  - apply hit_spec in I as [i [j [A [B H0]]]]. apply edge_spec in H0.
    simpl in A,B. destruct H0 as [D [_ [_ E]]].
    destruct A as [->|[->|[]]], B as [->|[->|[]]]; try contradiction.
    + exact E.
    + unfold area in *. nia.
Qed.

Local Transparent grid.
Lemma tiny p : p < board_size -> In p grid.
Proof. intros Hp. unfold grid. apply in_seq. lia. Qed.
Local Opaque grid.

Lemma at_least_three s : complete s -> 3 <= length s.
Proof.
  intros H. destruct s as [|a [|b [|c s]]]; [| | |cbn [length]; lia].
  - destruct (proj2 H 0 (tiny 0 ltac:(lia))) as [[]|E].
    apply hit_spec in E as [x [y [V _]]]. inversion V.
  - pose proof (proj2 H 0 (tiny 0 ltac:(lia))) as A.
    pose proof (proj2 H 1 (tiny 1 ltac:(lia))) as B.
    rewrite one_only in A,B. simpl in A,B. intuition congruence.
  - pose proof (two_on_line a b 0 H (tiny 0 ltac:(lia))) as A.
    pose proof (two_on_line a b 1 H (tiny 1 ltac:(lia))) as B.
    pose proof (two_on_line a b board_side H (tiny board_side ltac:(lia))) as C.
    unfold area in A,B,C.
    change (X 0) with 0%Z in A. change (Y 0) with 0%Z in A.
    change (X 1) with 1%Z in B. change (Y 1) with 0%Z in B.
    change (X board_side) with 0%Z in C. change (Y board_side) with 1%Z in C.
    assert (D : a = b) by (apply coords_injective; nia).
    pose proof (proj1 (proj1 H)) as N. apply NoDup_cons_iff in N.
    exfalso. apply (proj1 N). now left.
Qed.

(* A successful branch, expressed using the mathematical conditions. *)
Inductive retained (key : nat -> nat) (K : nat) : list nat -> Prop :=
| finished : forall s, complete s -> length s <= K -> retained key K s
| longer : forall s x, legal s -> step key s x -> window K s x ->
             retained key K (x::s) -> retained key K s.

Theorem safe_branch key s u t K :
  walk key s u t -> complete u -> length u <= K -> retained key K s.
Proof.
  intros W C Len. induction W as [s L|s x u t L D W IH].
  - now apply finished.
  - apply (longer key K s x); [assumption|assumption| |auto].
    eapply safe_window; eassumption.
Qed.

Theorem reduction key K :
  (forall s, length s = 3 -> legal s -> ~ retained key K s) ->
  forall u, complete u -> K < length u.
Proof.
  intros N u C. apply Nat.nle_gt. intro Len.
  pose proof (at_least_three _ C).
  destruct (reach key 3 (length u-3) u (proj1 C) ltac:(lia))
    as [s [v [L [P W]]]].
  assert (G : legal s) by (inversion W; assumption).
  pose proof (perm_complete _ _ P C) as V.
  apply (N s L G). apply (safe_branch _ _ _ _ _ W V).
  now rewrite <- (Permutation_length P).
Qed.
Print Assumptions reduction.
