(* This proof evaluates every required case inside Coq. *)
From Coq Require Import List Arith.
Require Import Grid CheckGrid.

Theorem at_least_eight : forall s, complete s -> 8 <= length s.
Proof.
  apply (check_all 7).
  vm_compute. reflexivity.
Qed.
Print Assumptions at_least_eight.
