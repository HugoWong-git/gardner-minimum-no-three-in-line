Require Import CheckGrid Split.
Lemma passed2 : check_part 8 (by_column 2) = true.
Proof. vm_compute. reflexivity. Qed.
