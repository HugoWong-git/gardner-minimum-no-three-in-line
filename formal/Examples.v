(* The interactive 11-dot example can be completed by either open move. *)
From Coq Require Import List Arith Bool Lia.
Require Import Grid.
Import ListNotations.

Definition trial := [56;72;74;84;86;97;99;111;113;117;121].
Definition available s p := negb (is_dot s p || hit s p).

Lemma trial_legal : legal trial.
Proof.
  assert (A : forallb (fun p => (p <? board_size) && negb (hit trial p)) trial = true)
     by (vm_compute; reflexivity).
  rewrite forallb_forall in A. split.
  - unfold trial. repeat (constructor; [simpl;intuition discriminate |]). constructor.
  - split.
    + intros p P. specialize (A _ P). apply andb_true_iff in A as [K _].
      unfold grid. apply in_seq. apply Nat.ltb_lt in K. lia.
    + intros p P. specialize (A _ P). apply andb_true_iff in A as [_ K].
      now apply negb_true_iff.
Qed.

Theorem only_two_moves : forall p, In p grid ->
  (~ In p trial /\ hit trial p = false <-> p=52 \/ p=53).
Proof.
  assert (A : filter (available trial) grid = [52;53]) by (vm_compute;reflexivity).
  intros p P.
  assert (V : In p (filter (available trial) grid) <-> p=52 \/ p=53).
  { rewrite A. simpl. intuition congruence. }
  rewrite filter_In in V. unfold available in V.
  rewrite negb_true_iff, orb_false_iff in V.
  assert (D : ~ In p trial <-> is_dot trial p = false).
  { rewrite <- dot_spec. destruct (is_dot trial p);intuition discriminate. }
  rewrite D. tauto.
Qed.

Theorem either_move_finishes :
  complete (52::trial) /\ complete (53::trial).
Proof.
  split; apply certify.
  - unfold trial. repeat (constructor; [simpl;intuition discriminate |]). constructor.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold trial. repeat (constructor; [simpl;intuition discriminate |]). constructor.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Print Assumptions trial_legal.
Print Assumptions only_two_moves.
Print Assumptions either_move_finishes.

Require Import Counting Extension.
Definition ten := [14;23;56;59;92;101;134;137;146;151].

Theorem ten_legal : legal ten.
Proof.
  assert (A : forallb (fun p => (p <? board_size) && negb (hit ten p)) ten = true)
     by (vm_compute; reflexivity).
  rewrite forallb_forall in A. split.
  - unfold ten. repeat (constructor; [simpl;intuition discriminate |]). constructor.
  - split.
    + intros p P. specialize (A _ P). apply andb_true_iff in A as [K _].
      unfold grid. apply in_seq. apply Nat.ltb_lt in K. lia.
    + intros p P. specialize (A _ P). apply andb_true_iff in A as [_ K].
      now apply negb_true_iff.
Qed.

Theorem ten_moves : filter (available ten) grid = [5;6].
Proof. vm_compute. reflexivity. Qed.
Theorem one_left : filter (available (5::ten)) grid = [6] /\
                   filter (available (6::ten)) grid = [5].
Proof. split; vm_compute; reflexivity. Qed.
Theorem ten_finishes : complete (5::6::ten).
Proof.
  apply certify.
  - unfold ten. repeat (constructor; [simpl;intuition discriminate |]). constructor.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem ten_blocks : h ten = 157.
Proof.
  pose proof (room_size ten) as V.
  assert (L : length (room ten) = 12) by (vm_compute;reflexivity). lia.
Qed.

Theorem optimal_if_twelve :
  (forall u, complete u -> 12 <= length u) ->
  (forall u, legal u -> h u <= h ten) /\
  (forall t, incl ten t -> complete t -> Permutation.Permutation t (5::6::ten)).
Proof.
  intros H. split.
  - intros u L. pose proof (coverage_bound _ _ H L).
    rewrite ten_blocks. lia.
  - intros t I C. assert (E : room ten = 5::6::ten) by (vm_compute;reflexivity).
    rewrite <- E.
    exact (unique_completion _ _ H ten_legal ltac:(rewrite ten_blocks;reflexivity) t I C).
Qed.
Print Assumptions ten_legal.
Print Assumptions ten_moves.
Print Assumptions one_left.
Print Assumptions ten_finishes.
Print Assumptions ten_blocks.
Print Assumptions optimal_if_twelve.
