Require Import CheckGrid Split.
Lemma passed3 : check_part 8 (by_column 3) = true.
Proof. vm_compute. reflexivity. Qed.
