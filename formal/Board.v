(* Square grid of side 13. The file is compiled as Board.v. *)
From Coq Require Import List Arith ZArith.
Import ListNotations.
Notation board_side := (13%nat).
Notation board_size := (169%nat).
Notation max_coord := (12%Z).

Example correct_size : board_size = board_side * board_side.
Proof. reflexivity. Qed.
Example correct_coord : max_coord = (Z.of_nat board_side - 1)%Z.
Proof. reflexivity. Qed.

Definition twelve : list nat :=
  [3; 9; 19; 41; 49; 68; 74; 93; 101; 109; 111; 123].
