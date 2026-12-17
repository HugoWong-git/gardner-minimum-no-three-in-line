(* Explicit external obligation. The type 'empty_search K' is a premise,
   never an axiom or a theorem claimed to follow from a text log. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry Square.
Import ListNotations.
Local Opaque grid image.

Definition code (s:list nat) :=
  match s with [a;b;c] => (a*board_size+b)*board_size+c | _ => 0 end.
Definition representative a b c : Prop :=
  a < b /\ b < c /\ c < board_size /\ legal [a;b;c] /\
  forall j v, j < 8 -> Permutation (map (image j) [a;b;c]) v ->
              code [a;b;c] <= code v.
Definition empty_search K : Prop :=
  forall a b c, representative a b c -> ~ retained distance2 K [a;b;c].

Lemma identity_symmetry : symmetry distance2 (fun x => x).
Proof. constructor; [auto|unfold injective_on;auto|tauto|auto]. Qed.

Local Transparent grid.
Lemma order_three a b c : legal [a;b;c] ->
   (forall v, Permutation [a;b;c] v -> code [a;b;c] <= code v) ->
   a < b /\ b < c /\ c < board_size.
Proof.
  intros [N [I _]] M.
  pose proof (M [b;a;c] (perm_swap b a [c])) as A.
  pose proof (M [a;c;b] (perm_skip a (perm_swap c b []))) as B.
  cbn [code] in A,B.
  apply NoDup_cons_iff in N as [X N]. apply NoDup_cons_iff in N as [Y N].
  assert (a<>b) by (intro E; apply X; now left).
  assert (b<>c) by (intro E; apply Y; now left).
  specialize (I c ltac:(now right;right;left)). unfold grid in I.
  apply in_seq in I. lia.
Qed.
Local Opaque grid.

Theorem triangle_reduction K : empty_search K ->
  forall u, complete u -> K < length u.
Proof.
  intros H u C. apply (least_start distance2 code 3 K); [|assumption|now apply at_least_three].
  intros s L Legal Best v t W D Size.
  assert (Min : forall q, Permutation s q -> code s <= code q).
  { intros q P. apply (Best _ identity_symmetry q). now rewrite map_id. }
  destruct s as [|a [|b [|c [|d ds]]]]; cbn [length] in L; try discriminate.
  destruct (order_three a b c Legal Min) as [A [B R]].
  apply (H a b c).
  - unfold representative. split; [exact A|]. split; [exact B|].
    split; [exact R|]. split; [exact Legal|].
    intros j q J. apply (Best _ (square_symmetry j J)).
  - exact (safe_branch _ _ _ _ _ W D Size).
Qed.

(* Conditional on the exhaustive finite check at budget 11. *)
Theorem minimum_if_empty :
  empty_search 11 ->
  (exists s, length s = 12 /\ complete s) /\
  (forall s, complete s -> 12 <= length s).
Proof.
  intros H. split; [exact upper_bound|exact (triangle_reduction 11 H)].
Qed.
Print Assumptions triangle_reduction.
Print Assumptions minimum_if_empty.
