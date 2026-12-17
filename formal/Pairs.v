(* Search obligation for the C++ implementation, using an unordered
   initial pair and a tie key constant on each square orbit. *)
From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry Square IntegerBound.
Import ListNotations.
Definition orbit_key p :=
  fold_right Nat.min board_size (map (fun j => image j p) (seq 0 8)).

Lemma orbit_table :
  forallb (fun j => forallb (fun p => orbit_key (image j p) =? orbit_key p) grid)
    (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma pair_symmetry j : j<8 -> symmetry orbit_key (image j).
Proof.
  intros J. destruct (square_symmetry j J) as [A B C _].
  constructor; [assumption|assumption|assumption|].
  intros i I. pose proof orbit_table as H. rewrite forallb_forall in H.
  specialize (H j ltac:(apply in_seq; lia)). rewrite forallb_forall in H.
  apply Nat.eqb_eq. exact (H i I).
Qed.

Inductive retained_pair (K:nat) : list nat -> Prop :=
| pair_finished : forall s, complete s -> length s <= K -> retained_pair K s
| pair_longer : forall s x, legal s -> step orbit_key s x -> integer_ok K s x ->
                retained_pair K (x::s) -> retained_pair K s.

Lemma integer_branch K s u t :
  walk orbit_key s u t -> complete u -> length u <= K ->
  2<=length s -> retained_pair K s.
Proof.
  intros W C Size. induction W as [s L|s x u t L D W IH]; intros M.
  - now apply pair_finished.
  - apply (pair_longer K s x); [assumption|assumption| |].
    + exact (integer_safe _ _ _ _ _ _ W M L D C Size).
    + apply IH; try assumption; cbn [length]; lia.
Qed.

Definition pair_code s :=
  match s with [a;b] => a*board_size+b | _ => 0 end.
Definition initial_pair K a b : Prop :=
  a < b /\ b < board_size /\ enough K [a;b] /\
  forall j v, j < 8 -> Permutation (map (image j) [a;b]) v ->
              pair_code [a;b] <= pair_code v.
Definition empty_pair_search K :=
  forall a b, initial_pair K a b -> ~ retained_pair K [a;b].

Lemma pair_identity : symmetry orbit_key (fun x => x).
Proof. constructor; [auto|unfold injective_on;auto|tauto|auto]. Qed.

Theorem pair_reduction K : empty_pair_search K ->
  forall u, complete u -> K < length u.
Proof.
  intros H u C. apply (least_start orbit_key pair_code 2 K);
    [|assumption|pose proof (at_least_three _ C); lia].
  intros s L Legal Best v t W D Size.
  destruct s as [|a [|b [|c cs]]]; cbn [length] in L; try discriminate.
  apply (H a b).
  - split.
    + assert (P : pair_code [a;b] <= pair_code [b;a]).
      { apply (Best _ pair_identity). rewrite map_id. apply perm_swap. }
      pose proof (proj1 Legal) as N. apply NoDup_cons_iff in N.
      assert (a<>b) by (intros E; apply (proj1 N); now left).
      cbn [pair_code] in P. lia.
    + split.
      * pose proof (proj1 (proj2 Legal) b (or_intror (or_introl eq_refl))) as I.
        unfold grid in I. apply in_seq in I. lia.
      * split.
        -- exact (enough_safe _ _ _ _ _ W ltac:(cbn;lia) D Size).
        -- intros j q J. apply (Best _ (pair_symmetry j J)).
  - apply (integer_branch _ _ _ _ W D Size). cbn. lia.
Qed.

Theorem minimum_if_pairs_empty :
  empty_pair_search 11 ->
  (exists s, length s = 12 /\ complete s) /\
  (forall s, complete s -> 12 <= length s).
Proof.
  intro H. split; [exact upper_bound|exact (pair_reduction _ H)].
Qed.
Print Assumptions pair_reduction.
Print Assumptions minimum_if_pairs_empty.
