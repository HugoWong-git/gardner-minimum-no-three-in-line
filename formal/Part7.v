Require Import CheckGrid Split.
Lemma passed7 : check_part 8 (by_column 7) = true.
Proof. vm_compute. reflexivity. Qed.
