Require Import CheckGrid Split.
Lemma passed5 : check_part 8 (by_column 5) = true.
Proof. vm_compute. reflexivity. Qed.
