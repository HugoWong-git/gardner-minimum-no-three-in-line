(* Side 13. This computation includes every fully symmetric placement
   of at most 16 dots. All 44 solutions have exactly 16 dots. *)
From Coq Require Import List Arith.
Require Import Grid Masks FullSquare.

Theorem all_minimizers : classification 16 44.
Proof.
  apply (count_correct board_lines _ _ board_lines_spec).
  vm_compute. reflexivity.
Qed.

Theorem fully_symmetric_minimum :
  (exists s, length s = 16 /\ complete s /\ full_symmetry s) /\
  (forall s, complete s -> full_symmetry s -> 16 <= length s).
Proof.
  apply (classification_minimum 16 44 all_minimizers).
  now apply Nat.lt_0_succ.
Qed.
Print Assumptions all_minimizers.
Print Assumptions fully_symmetric_minimum.
