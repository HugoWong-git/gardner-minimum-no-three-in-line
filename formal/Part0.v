Require Import CheckGrid Split.
Lemma passed0 : check_part 8 (by_column 0) = true.
Proof. vm_compute. reflexivity. Qed.
