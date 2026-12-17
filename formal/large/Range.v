(* The statements below mention no generated definitions. Verified contains
   explicit points and successful checks of the constructions. *)
From Coq Require Import List ZArith Lia.
Require Import LargeGrid Verified.

Theorem whole_interval (n : nat) :
    32 <= n <= 100 ->
    exists s : list point, complete n s /\ 10 * length s <= 9 * n.
Proof.
  intro H. change (upper n).
  apply (proj1 (Forall_forall upper _) all_examples).
  apply in_seq. lia.
Qed.

Theorem side_96 :
    exists s : list point, complete 96 s /\ length s <= 84.
Proof.
  destruct example96 as [L C].
  exists dots96. split. exact C. rewrite L. lia.
Qed.

Theorem side_100 :
    exists s : list point, complete 100 s /\ length s <= 84.
Proof.
  destruct example100 as [L C].
  exists dots100. split. exact C. rewrite L. lia.
Qed.

Print Assumptions whole_interval.
Print Assumptions side_96.
Print Assumptions side_100.
