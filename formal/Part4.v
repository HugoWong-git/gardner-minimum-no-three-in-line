Require Import CheckGrid Split.
Lemma passed4 : check_part 8 (by_column 4) = true.
Proof. vm_compute. reflexivity. Qed.
