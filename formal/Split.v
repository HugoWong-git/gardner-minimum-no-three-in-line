(* Partition the starting pairs by the second site modulo eight.
   This allows each evaluation to be checked in a separate file. *)
From Coq Require Import List Arith Bool Lia.
Require Import Grid Pairs CheckGrid.

Definition by_column (j:nat) (_ b:nat) := Nat.eqb (b mod 8) j.

Theorem combine K :
  (forall j, j < 8 -> check_part K (by_column j) = true) ->
  forall s, complete s -> K < length s.
Proof.
  intros V. apply pair_reduction. unfold empty_pair_search.
  intros a b I.
  eapply (part_sound K (by_column (b mod 8)) a b).
  - apply V. apply Nat.mod_upper_bound. lia.
  - unfold by_column. apply Nat.eqb_refl.
  - exact I.
Qed.
