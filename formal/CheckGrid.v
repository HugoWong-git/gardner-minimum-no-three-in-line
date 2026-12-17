(* From the Boolean procedure to a lower bound on the actual grid.
   The start test is a direct implementation of the sorted pair orbit rule. *)
From Coq Require Import List Arith Lia Bool NArith Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry Square Lines Updates
               IntegerBound Pairs Masks Scan.
Import ListNotations.

Definition lex_test a b u v :=
  (a <? u) || ((a =? u) && (b <=? v)).
Definition canonical a b :=
  forallb (fun j =>
    let x := image j a in
    let y := image j b in
    lex_test a b (Nat.min x y) (Nat.max x y)) (seq 0 8).
Lemma initial_canonical K a b : initial_pair K a b -> canonical a b = true.
Proof.
  intros [A [B [_ H]]]. unfold canonical. apply forallb_forall.
  intros j J. apply in_seq in J. assert (T : j<8) by lia.
  pose proof (stays _ _ (square_symmetry _ T) _ (tiny a ltac:(lia))) as X.
  pose proof (stays _ _ (square_symmetry _ T) _ (tiny b B)) as Y.
  unfold grid in X,Y. apply in_seq in X,Y.
  pose proof (H j _ T (Permutation_refl _)) as P.
  pose proof (H j _ T (perm_swap (image j b) (image j a) [])) as Q.
  cbn [pair_code map] in P,Q. cbv zeta. unfold lex_test.
  rewrite orb_true_iff,andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Nat.leb_le. lia.
Qed.

Local Opaque hit grid once h.
Lemma hit_pair p a b : hit [a;b] p = edge p a b.
Proof.
  apply eq_true_iff_eq. rewrite hit_spec. split.
  - intros [u [v [U [V E]]]]. simpl in U,V.
    destruct U as [-> | [-> |[]]], V as [-> | [-> |[]]].
    + apply edge_spec in E. tauto.
    + exact E.
    + now apply edge_turn.
    + apply edge_spec in E. tauto.
  - intros H. exists a,b. cbn [In]. auto.
Qed.
Lemma start_values K lines a b :
  line_correct lines -> initial_pair K a b ->
  models (lines a b) (hit [a;b]) /\ models (lines a b) (once [a;b]).
Proof.
  intros L [A [B _]].
  assert (H : models (lines a b) (hit [a;b])).
  { intros p P. rewrite hit_pair. apply L; try assumption; apply tiny; lia. }
  assert (G : legal [a;b]).
  { split.
    - constructor; [simpl;intuition lia|]. constructor; [auto|constructor].
    - split.
      + intros i [<-|[<-|[]]];apply tiny;lia.
      + intros i I. rewrite hit_pair. destruct (edge i a b) eqn:E; [|reflexivity].
        apply edge_spec in E. simpl in I. intuition congruence. }
  split; [exact H|]. intros p P. rewrite (H p P).
  apply eq_true_iff_eq. rewrite hit_pair, (once_spec _ _ G).
  split.
  - intro E. exists a,b. unfold only_pair. split; [now left|].
    split; [now right;left|]. split; [exact E|]. intros c d C D F.
    apply edge_spec in F. simpl in C,D. intuition congruence.
  - intros [c [d [C [D [E _]]]]]. rewrite <- hit_pair.
    apply hit_spec. exists c,d. auto.
Qed.

Definition pair_test (lines:table) keys K a b :=
  if (a <? b) && canonical a b then
    let m := lines a b in
    let n := card m in
    if n + future (K-2) 2 n <? board_size-K then true
    else scan lines keys (K-2) K [a;b] m m
  else true.

Lemma test_sound K lines keys a b :
  line_correct lines -> keys_ok keys -> initial_pair K a b ->
  pair_test lines keys K a b = true -> ~retained_pair K [a;b].
Proof.
  intros L Key Root.
  destruct (start_values _ _ _ _ L Root) as [C U].
  pose proof (initial_canonical _ _ _ Root) as M.
  destruct Root as [A [B [E _]]]. unfold enough in E. cbn [length] in E.
  unfold pair_test. rewrite (proj2 (Nat.ltb_lt _ _) A), M.
  assert (N : board_size-K <= card (lines a b) + future (K-2) 2 (card (lines a b))).
  { rewrite (h_correct _ _ C) at 1. rewrite (e_correct _ _ U). exact E. }
  cbv zeta. rewrite (proj2 (Nat.ltb_ge _ _) N).
  intros D. exact (scan_sound _ _ L Key (K-2) K [a;b] _ _ ltac:(cbn [length];lia) C U D).
Qed.

Definition check_part K (choose:nat->nat->bool) :=
  let lines := board_lines in
  let keys := memo orbit_key 0 in
  forallb (fun a => forallb (fun b =>
    if choose a b then pair_test lines keys K a b else true) grid) grid.

Lemma part_sound K choose a b :
  check_part K choose = true -> choose a b = true -> initial_pair K a b ->
  ~retained_pair K [a;b].
Proof.
  intros H Use R. unfold check_part in H. cbv zeta in H.
  destruct R as [A [B E]].
  apply forallb_forall with (x:=a) in H; [|apply tiny;lia].
  apply forallb_forall with (x:=b) in H; [|apply tiny;lia].
  rewrite Use in H.
  apply (test_sound K board_lines (memo orbit_key 0) a b board_lines_spec).
  - intros i I. now apply memo_spec.
  - unfold initial_pair. auto.
  - exact H.
Qed.

Theorem check_all K : check_part K (fun _ _ => true) = true ->
  forall s, complete s -> K < length s.
Proof.
  intros E. apply pair_reduction.
  intros a b R. exact (part_sound _ _ a b E eq_refl R).
Qed.
Print Assumptions check_all.
