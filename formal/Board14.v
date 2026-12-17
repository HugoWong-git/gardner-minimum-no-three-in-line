(* Square grid of side 14. The file is compiled as Board.v. *)
From Coq Require Import List Arith ZArith.
Import ListNotations.
Notation board_side := (14%nat).
Notation board_size := (196%nat).
Notation max_coord := (13%Z).

Example correct_size : board_size = board_side * board_side.
Proof. reflexivity. Qed.
Example correct_coord : max_coord = (Z.of_nat board_side - 1)%Z.
Proof. reflexivity. Qed.

Definition twelve : list nat :=
  [0; 13; 32; 37; 58; 67; 128; 137; 158; 163; 182; 195].
