(* A hint for one row packs the two indices for each site into two bytes.
   No property of the encoding or of the hint writer is assumed. A check can
   succeed only if it retrieves two distinct dots with zero signed area. *)
From Coq Require Import List ZArith Bool Lia.
Require Import LargeGrid.
Import ListNotations.
Local Open Scope Z_scope.

Definition index_at (code offset : N) :=
  N.to_nat (N.land (N.shiftr code offset) 255).
Definition witnessed (s : list point) (hints : list N) (p : point) : bool :=
  let row := nth (Z.to_nat (snd p - 1)) hints 0%N in
  let j := (16 * Z.to_N (fst p - 1))%N in
  match nth_error s (index_at row j),
        nth_error s (index_at row (j + 8)) with
  | Some a, Some b => negb (same a b) && Z.eqb (area a b p) 0
  | _, _ => false
  end.

Lemma witnessed_ok s h p : witnessed s h p = true ->
    exists a b, In a s /\ In b s /\ a <> b /\ area a b p = 0.
Proof.
  unfold witnessed.
  destruct (nth_error s _) as [a|] eqn:E; [|discriminate].
  apply nth_error_In in E.
  destruct (nth_error s _) as [b|] eqn:F; [|discriminate].
  rewrite andb_true_iff, negb_true_iff, Z.eqb_eq. intros [D A].
  exists a,b. repeat split.
  - exact E.
  - eapply nth_error_In. exact F.
  - rewrite <- same_iff. congruence.
  - exact A.
Qed.

Lemma checked_complete n s (h : list N) :
    distinct s = true ->
    forallb (is_inside n) s = true ->
    no_triple s = true ->
    checks n (witnessed s h) = true ->
    complete n s.
Proof.
  intros D I T W. split.
  - now apply legal_ok.
  - intros p H. right. apply (witnessed_ok _ h).
    apply (checks_ok _ _ W p H).
Qed.
