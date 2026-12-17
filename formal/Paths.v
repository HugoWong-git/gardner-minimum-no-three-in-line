(* Choosing the next deletion, with a secondary key for ties, never
   prevents reaching a complete legal set up to reordering its dots. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid Counting.
Import ListNotations.
Local Opaque grid h hit.

Lemma perm_incl {A} (s t : list A) : Permutation s t -> incl s t.
Proof. intros P p H. eapply Permutation_in; eassumption. Qed.

Lemma perm_legal s t : Permutation s t -> legal s -> legal t.
Proof.
  intros P L. apply (subset_legal t s L).
  - apply (Permutation_NoDup P). exact (proj1 L).
  - apply perm_incl. now symmetry.
Qed.

Lemma perm_complete s t : Permutation s t -> complete s -> complete t.
Proof.
  intros P [L C]. split; [now apply (perm_legal s t)|].
  intros p H. destruct (C p H) as [A|A].
  - left. eapply Permutation_in; eassumption.
  - right. apply (hit_mono s t p (perm_incl s t P)). exact A.
Qed.
Lemma perm_cost s t i : Permutation s t -> cost s i = cost t i.
Proof.
  intros P. pose proof (perm_incl _ _ P) as I.
  pose proof (perm_incl _ _ (Permutation_sym P)) as J.
  pose proof (h_le _ _ I). pose proof (h_le _ _ J).
  pose proof (h_le _ _ (drop_mono i _ _ I)).
  pose proof (h_le _ _ (drop_mono i _ _ J)).
  unfold cost. lia.
Qed.

Section Steps.
Variable key : nat -> nat.

Definition earlier (s:list nat) (x y:nat) :=
  cost s x < cost s y \/ (cost s x = cost s y /\ key x <= key y).
Definition cheapest (s:list nat) (x:nat) :=
  forall i, In i s -> earlier s x i.

Lemma perm_cheapest s t x : Permutation s t -> cheapest s x -> cheapest t x.
Proof.
  intros P C i I. apply (perm_incl _ _ (Permutation_sym P)) in I.
  specialize (C i I). unfold earlier. rewrite <- (perm_cost s t x P),
    <- (perm_cost s t i P). exact C.
Qed.

Lemma pick_min s y ys : exists x, In x (y::ys) /\
                            forall i, In i (y::ys) -> earlier s x i.
Proof.
  revert y. induction ys as [|z ys IH]; intro y.
  - exists y. split; [now left|]. intros i [E|E]; [subst i; unfold earlier; lia|inversion E].
  - destruct (IH z) as [x [X C]].
    assert (M : earlier s y x \/ earlier s x y) by (unfold earlier; lia).
    destruct M as [M|M].
    + exists y. split; [now left|]. intros i [E|I].
      * subst i. unfold earlier. lia.
      * specialize (C i I). unfold earlier in *. lia.
    + exists x. split; [now right|]. intros i [E|I]; [now subst i|auto].
Qed.

Definition step s x := ~ In x s /\ legal (x::s) /\ cheapest (x::s) x.

Inductive walk : list nat -> list nat -> nat -> Prop :=
| at_start : forall s, legal s -> walk s s 0
| add_dot : forall s x u t, legal s -> step s x ->
             walk (x::s) u t -> walk s u (S t).

Lemma walk_append s u t : walk s u t ->
  forall x, step u x -> walk s (x::u) (S t).
Proof.
  intros W. induction W as [s L|s y u t L D W IH]; intros x E.
  - apply (add_dot s x); [assumption|assumption|].
    apply at_start. exact (proj1 (proj2 E)).
  - apply (add_dot s y); [assumption|assumption|auto].
Qed.

Lemma walk_len s u t : walk s u t -> length u = length s + t.
Proof. intros W. induction W; cbn [length] in *; lia. Qed.

Lemma walk_incl s u t : walk s u t -> incl s u.
Proof.
  intros W. induction W as [s L|s x u t L D W IH]; [apply incl_refl|].
  intros i I. apply IH. now right.
Qed.

Theorem reach m t :
  forall f, legal f -> length f = m+t ->
  exists s u, length s = m /\ Permutation f u /\ walk s u t.
Proof.
  induction t as [|t IH]; intros f L Len.
  - exists f,f. rewrite Nat.add_0_r in Len. split; [assumption|].
    split; [reflexivity|now apply at_start].
  - assert (M : exists x, In x f /\ cheapest f x).
    { destruct f as [|y ys]; [simpl in Len; lia|]. apply pick_min. }
    destruct M as [x [I C]]. apply in_split in I as [l [r E]].
    assert (P : Permutation f (x::l++r)).
    { rewrite E. symmetry. apply Permutation_middle. }
    pose proof (perm_legal _ _ P L) as [Nd [Incl Good]].
    apply NoDup_cons_iff in Nd as [N Nd].
    assert (LT : legal (l++r)).
    { apply (subset_legal _ f L Nd). eapply incl_tran;
        [apply incl_tl; apply incl_refl|apply perm_incl; symmetry; exact P]. }
    pose proof (Permutation_length P) as PL. cbn [length] in PL.
    destruct (IH (l++r) LT ltac:(lia)) as [s [u [Sm [Q W]]]].
    pose proof (Permutation_trans P (perm_skip x Q)) as PQ.
    exists s,(x::u). split; [exact Sm|]. split; [exact PQ|].
    apply (walk_append s u t W). unfold step. split.
    + intros U. apply N. now apply (perm_incl _ _ (Permutation_sym Q)).
    + split; [apply (perm_legal _ _ PQ)|apply (perm_cheapest _ _ _ PQ)];
      assumption.
Qed.

(* Any reordering of the initial triple is valid. *)
Lemma walk_reorder s u t : walk s u t ->
  forall s', Permutation s s' ->
  exists u', Permutation u u' /\ walk s' u' t.
Proof.
  intros W. induction W as [s L|s x u t L [N [Good C]] W IH]; intros s' P.
  - exists s'. split; [exact P|apply at_start; eapply perm_legal; eassumption].
  - pose proof (perm_skip x P) as Q.
    destruct (IH (x::s') Q) as [u' [U V]].
    exists u'. split; [exact U|].
    apply (add_dot s' x); [eapply perm_legal; eassumption| |exact V].
    unfold step. split; [intros I; apply N; now apply (perm_incl _ _ (Permutation_sym P))|].
    split; [apply (perm_legal _ _ Q)|apply (perm_cheapest _ _ _ Q)]; assumption.
Qed.
End Steps.

Print Assumptions reach.
