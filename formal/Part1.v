Require Import CheckGrid Split.
Lemma passed1 : check_part 8 (by_column 1) = true.
Proof. vm_compute. reflexivity. Qed.
