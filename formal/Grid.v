(* Grid sites are numbered from zero in row-major order.
   For (column,row), the index is board_side*(row-1)+column-1. *)
Require Export Board.
From Coq Require Import List Arith Lia Bool ZArith.
From Coq Require Import Sorting.Permutation.
Import ListNotations.

Definition grid := seq 0 board_size.
Definition X (p : nat) : Z := Z.of_nat (p mod board_side).
Definition Y (p : nat) : Z := Z.of_nat (p / board_side).
Definition area (p a b : nat) : Z :=
  ((X a-X p)*(Y b-Y p) - (X b-X p)*(Y a-Y p))%Z.

Definition edge (p a b : nat) : bool :=
  negb (Nat.eqb a b || Nat.eqb p a || Nat.eqb p b) &&
  Z.eqb (area p a b) 0.
Definition hit (s : list nat) (p : nat) :=
  existsb (fun a => existsb (edge p a) s) s.
Definition legal (s : list nat) : Prop :=
  NoDup s /\ incl s grid /\ (forall p, In p s -> hit s p = false).
Definition complete (s : list nat) : Prop :=
  legal s /\ forall p, In p grid -> In p s \/ hit s p = true.

Lemma edge_spec p a b :
  edge p a b = true <->
  a <> b /\ p <> a /\ p <> b /\ area p a b = 0%Z.
Proof.
  unfold edge. rewrite andb_true_iff, negb_true_iff, !orb_false_iff.
  rewrite !Nat.eqb_neq, Z.eqb_eq. tauto.
Qed.

Lemma hit_spec s p :
  hit s p = true <->
  exists a b, In a s /\ In b s /\ edge p a b = true.
Proof.
  unfold hit. rewrite existsb_exists.
  split.
  - intros [a [Ha Hb]]. apply existsb_exists in Hb as [b [Hb He]].
    exists a,b. auto.
  - intros [a [b [Ha [Hb He]]]]. exists a. split; [assumption|].
    apply existsb_exists. exists b. auto.
Qed.

Lemma hit_mono s t p : incl s t -> hit s p = true -> hit t p = true.
Proof.
  intros I H. apply hit_spec in H as [a [b [Ha [Hb He]]]].
  apply hit_spec. exists a,b. auto.
Qed.

Lemma subset_legal s t : legal t -> NoDup s -> incl s t -> legal s.
Proof.
  intros [_ [It Lt]] Ns Is. split; [assumption|]. split.
  - eapply incl_tran; eassumption.
  - intros p H. destruct (hit s p) eqn:Hp; [|reflexivity].
    apply (hit_mono s t p Is) in Hp. rewrite (Lt p (Is _ H)) in Hp.
    discriminate.
Qed.

Definition is_dot (s : list nat) (p : nat) := existsb (Nat.eqb p) s.
Lemma dot_spec s p : is_dot s p = true <-> In p s.
Proof.
  unfold is_dot. rewrite existsb_exists. split.
  - intros [v [H E]]. apply Nat.eqb_eq in E. now subst v.
  - intros H. exists p. split; [assumption | apply Nat.eqb_refl].
Qed.

(* Reflect the finite tests into a proposition about every grid site. *)
Lemma certify s :
  NoDup s ->
  forallb (fun p => (p <? board_size) && negb (hit s p)) s = true ->
  forallb (fun p => is_dot s p || hit s p) grid = true ->
  complete s.
Proof.
  intros Nd A B. rewrite forallb_forall in A,B.
  split.
  - split; [assumption|]. split.
    + intros p H. specialize (A p H). apply andb_true_iff in A as [A _].
      apply Nat.ltb_lt in A. unfold grid. apply in_seq. lia.
    + intros p H. specialize (A p H). apply andb_true_iff in A as [_ A].
      now apply negb_true_iff.
  - intros p H. specialize (B p H). apply orb_true_iff in B.
    now rewrite dot_spec in B.
Qed.

Theorem upper_bound : exists s, length s = 12 /\ complete s.
Proof.
  exists twelve. split; [reflexivity|]. apply certify.
  - unfold twelve. repeat (constructor; [simpl; intuition discriminate |]).
    constructor.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Print Assumptions upper_bound.
