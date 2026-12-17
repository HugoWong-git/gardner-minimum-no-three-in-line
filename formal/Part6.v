Require Import CheckGrid Split.
Lemma passed6 : check_part 8 (by_column 6) = true.
Proof. vm_compute. reflexivity. Qed.
