(* Check an explicit construction on a square grid by exact integer arithmetic.
   The coordinates are (column, row), both starting at one. *)
From Coq Require Import List ZArith Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.

Definition point := (Z * Z)%type.
Definition inside (n:nat) (p:point) :=
  1 <= fst p <= Z.of_nat n /\ 1 <= snd p <= Z.of_nat n.
Definition area (a b p:point) :=
  (fst a - fst p) * (snd b - snd p) - (fst b - fst p) * (snd a - snd p).
Definition legal n (s:list point) :=
  NoDup s /\ (forall p, In p s -> inside n p) /\
  (forall a b p, In a s -> In b s -> In p s ->
    a <> b -> a <> p -> b <> p -> area a b p <> 0).
Definition complete n (s:list point) :=
  legal n s /\ (forall p, inside n p -> In p s \/
    exists a b, In a s /\ In b s /\ a <> b /\ area a b p = 0).

Definition same (a b:point) :=
  Z.eqb (fst a) (fst b) && Z.eqb (snd a) (snd b).
Lemma same_iff a b : same a b = true <-> a = b.
Proof.
  destruct a as [x y], b as [u v]. unfold same. simpl.
  rewrite andb_true_iff, !Z.eqb_eq. intuition congruence.
Qed.

Definition member p s := existsb (same p) s.
Lemma member_iff p s : member p s = true <-> In p s.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros [a [Ha E]]. apply same_iff in E. now subst.
  - intros H. exists p. split. exact H. now apply same_iff.
Qed.

Fixpoint distinct (s:list point) : bool :=
  match s with
  | [] => true
  | a::t => negb (member a t) && distinct t
  end.
Lemma distinct_ok s : distinct s = true -> NoDup s.
Proof.
  induction s as [|a s IH]. constructor.
  simpl. rewrite andb_true_iff, negb_true_iff. intros [H K].
  constructor. rewrite <- member_iff. congruence. auto.
Qed.

Definition is_inside (n:nat) (p:point) :=
  (1 <=? fst p) && (fst p <=? Z.of_nat n) &&
  (1 <=? snd p) && (snd p <=? Z.of_nat n).
Definition no_triple (s:list point) :=
  forallb (fun a => forallb (fun b =>
    same a b || forallb (fun p =>
      same a p || same b p || negb (Z.eqb (area a b p) 0)) s) s) s.

Lemma legal_ok n s : distinct s = true ->
  forallb (is_inside n) s = true -> no_triple s = true -> legal n s.
Proof.
  intros D B T. split. now apply distinct_ok. split.
  - intros p H. apply forallb_forall with (x:=p) in B; auto.
    unfold is_inside in B. rewrite !andb_true_iff, !Z.leb_le in B.
    unfold inside. tauto.
  - intros a b p A B' C R U V. unfold no_triple in T.
    apply forallb_forall with (x:=a) in T; auto.
    apply forallb_forall with (x:=b) in T; auto.
    rewrite orb_true_iff, same_iff in T. destruct T as [T|T]. contradiction.
    apply forallb_forall with (x:=p) in T; auto.
    rewrite !orb_true_iff, !same_iff, negb_true_iff, Z.eqb_neq in T. tauto.
Qed.

Definition checks (n:nat) (f:point->bool) :=
  forallb (fun y => forallb (fun x => f (Z.of_nat x, Z.of_nat y))
                            (seq 1 n)) (seq 1 n).
Lemma checks_ok n f : checks n f = true -> forall p, inside n p -> f p = true.
Proof.
  intros H [x y] I. unfold inside in I. simpl in I.
  unfold checks in H.
  apply forallb_forall with (x:=Z.to_nat y) in H; [|apply in_seq; lia].
  apply forallb_forall with (x:=Z.to_nat x) in H; [|apply in_seq; lia].
  rewrite !Z2Nat.id in H by lia. exact H.
Qed.

Definition upper (n : nat) :=
  exists s : list point, complete n s /\ (10 * length s <= 9 * n)%nat.

Lemma size_bound n s k : length s = k -> complete n s ->
    (10 * k <= 9 * n)%nat -> upper n.
Proof.
  intros L C B. exists s. split. exact C. now rewrite L.
Qed.
