From Coq Require Import List Arith Lia.
Require Import Grid CheckGrid Split Part0 Part1 Part2 Part3 Part4 Part5 Part6 Part7.

(* The eight subproofs evaluate every relevant pair up to budget eight. *)
Theorem at_least_nine : forall s, complete s -> 9 <= length s.
Proof.
  apply (combine 8). intros j H.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia.
  - exact passed0.
  - exact passed1.
  - exact passed2.
  - exact passed3.
  - exact passed4.
  - exact passed5.
  - exact passed6.
  - exact passed7.
Qed.
Print Assumptions at_least_nine.
