(* Finite bridge from explicit prefixes to the large-side argument.
   We check primality by trial division. No evidence from a sieve is assumed. *)
From Coq Require Import List ZArith Znumtheory Lia Bool.
Require Import LargeGrid Lift Band Transfer Primes.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Fixpoint trial (fuel:nat) (d p:Z) : bool :=
  match fuel with
  | O => false
  | S next => if p <? d*d then true else
                negb (p mod d =? 0) && trial next (d+1) p
  end.
Lemma trial_ok k d p : 2<=d -> trial k d p=true ->
   forall i, d<=i -> i*i<=p -> ~(i|p).
Proof.
  revert d. induction k as [|k IH];intros d D H;cbn [trial] in H;[discriminate|].
  destruct (p<?d*d) eqn:E.
  - apply Z.ltb_lt in E. intros i I B. nia.
  - rewrite andb_true_iff,negb_true_iff,Z.eqb_neq in H. destruct H as [N R].
    intros i I B. destruct (Z.eq_dec i d) as [->|J].
    + intro K. apply N. now apply Z.mod_divide;[lia|].
    + apply (IH (d+1) ltac:(lia) R);lia.
Qed.
Definition isprime p := (3<?p) && trial 640 2 p.
Lemma prime_ok p : isprime p=true -> goodprime p.
Proof.
  unfold isprime. rewrite andb_true_iff,Z.ltb_lt. intros [H T].
  split;[apply prime_alt;split;[lia|]|exact H].
  intros n N [d D]. pose proof (trial_ok 640 2 p ltac:(lia) T) as W.
  destruct (Z_le_dec (n*n) p).
  - apply (W n ltac:(lia) ltac:(lia)). now exists d.
  - assert (2<=d) by nia. assert (d<n) by nia.
    apply (W d ltac:(lia) ltac:(nia)). exists n. nia.
Qed.

Definition endpoint p := (1920*p-8000)/479.
Definition fits n := exists s, complete n s /\ 20*z (length s)<=39*z n.
Lemma covered_interval p n : goodprime p -> 2960*p+8000<=741*z n -> z n<=endpoint p -> fits n.
Proof.
  intros P A B. pose proof (proj2 P).
  destruct (uniform_bound p n P ltac:(lia)) as [s [S K]].
  exists s. split;[assumption|]. unfold endpoint in B.
  pose proof (Z.div_mod (1920*p-8000) 479 ltac:(lia)).
  pose proof (Z.mod_pos_bound (1920*p-8000) 479 ltac:(lia)). lia.
Qed.

Fixpoint covers (lo hi:Z) (ps:list Z) : bool :=
  match ps with
  | [] => hi <? lo
  | p::xs => isprime p && (2960*p+8000<=?741*lo) && (lo<=?endpoint p) &&
                covers (endpoint p+1) hi xs
  end.
Lemma intervals ps lo hi : covers lo hi ps=true ->
     forall n,z n>=lo -> z n<=hi -> fits n.
Proof.
  revert lo. induction ps as [|p ps IH]; intros lo E n A B;cbn [covers] in E.
  - apply Z.ltb_lt in E. lia.
  - rewrite !andb_true_iff,!Z.leb_le in E. destruct E as [[[P C] D] H].
    destruct (Z_le_dec (z n) (endpoint p)).
    + apply (covered_interval p);[now apply prime_ok|lia|lia].
    + apply (IH _ H);lia.
Qed.

(* A prime in the top 0.1 percent of the interval ending at n/4
   suffices from this point on. The source for that input is in the note. *)
Lemma large_side p n : 1600000<=z n -> goodprime p ->
   999*z n < 4000*p -> 4*p<=z n -> fits n.
Proof.
  intros N P U W. destruct (uniform_bound p n P ltac:(lia)) as [s [S K]].
  exists s. split;[assumption|lia].
Qed.
Lemma test_range : covers 50000 1600000 primes = true.
Proof. vm_compute. reflexivity. Qed.
Opaque primes.
Theorem finite_bridge n : 50000<=z n<=1600000 -> fits n.
Proof.
  intros [A B]. exact (intervals primes 50000 1600000 test_range n ltac:(lia) B).
Qed.
(* A complete placement on side 40,000 with at most 57,500 dots
   bridges to side 50,000 without needing more coordinates. *)
Theorem prefix_extension n a : 40000<=z n<=50000 ->
  complete (Z.to_nat 40000) a -> z (length a)<=57500 -> fits n.
Proof.
  intros N A L. destruct (pad (Z.to_nat 40000) n a ltac:(lia) A) as [d [D W]].
  exists d. split;[assumption|lia].
Qed.
Print Assumptions prefix_extension.
Print Assumptions finite_bridge.
Print Assumptions large_side.
