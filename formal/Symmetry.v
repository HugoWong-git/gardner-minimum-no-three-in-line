(* A symmetry may be applied once to the whole path, whether or not
   any of the configurations has symmetry of its own. *)
From Coq Require Import List Arith Lia Bool Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction.
Import ListNotations.

Lemma grid_nodup : NoDup grid.
Proof. unfold grid. apply seq_NoDup. Qed.
Local Opaque grid hit edge.

Definition injective_on (f:nat->nat) (v:list nat) :=
  forall x y, In x v -> In y v -> f x = f y -> x=y.

Record symmetry (key f:nat->nat) : Prop := {
  stays : forall i, In i grid -> In (f i) grid;
  one_one : injective_on f grid;
  same_edge : forall p i j, In p grid -> In i grid -> In j grid ->
     (edge (f p) (f i) (f j) = true <-> edge p i j = true);
  same_key : forall i, In i grid -> key (f i) = key i
}.

Lemma total_permutation s u b : Permutation s u -> total s b = total u b.
Proof.
  intros P. induction P; cbn [total]; lia.
Qed.
Lemma total_map s f b : total (map f s) b = total s (fun i => b (f i)).
Proof. induction s; cbn [total map]; congruence. Qed.

Section Maps.
Variables key f:nat->nat.
Hypothesis F : symmetry key f.

Lemma unique_image s : NoDup s -> incl s grid -> NoDup (map f s).
Proof.
  intros D. induction D as [|x s X D IH]; intros I; cbn [map]; constructor.
  - intros H. apply in_map_iff in H as [y [E Y]].
    assert (A : y=x).
    { apply (one_one _ _ F y x); [apply I;now right|apply I;now left|assumption]. }
    now subst y.
  - apply IH. intros y Y. apply I. now right.
Qed.

Lemma mapped_grid : Permutation (map f grid) grid.
Proof.
  assert (A : NoDup (map f grid)) by (apply unique_image; [apply grid_nodup|apply incl_refl]).
  assert (B : incl (map f grid) grid).
  { intros i I. apply in_map_iff in I as [x [<- X]]. now apply (stays _ _ F). }
  apply NoDup_Permutation; [exact A|apply grid_nodup|].
  intros p. split; [auto|]. apply NoDup_length_incl; [exact A|rewrite length_map;lia|exact B].
Qed.

Lemma mapped_hit s p : incl s grid -> In p grid ->
      hit (map f s) (f p) = hit s p.
Proof.
  intros I P. apply eq_true_iff_eq. rewrite !hit_spec.
  split.
  - intros [a [b [A [B E]]]].
    apply in_map_iff in A as [x [<- X]]. apply in_map_iff in B as [y [<- Y]].
    exists x,y. rewrite <- (same_edge _ _ F _ _ _ P (I _ X) (I _ Y)). auto.
  - intros [x [y [X [Y E]]]]. exists (f x),(f y).
    rewrite (same_edge _ _ F _ _ _ P (I _ X) (I _ Y)).
    split; [now apply in_map|]. split; [now apply in_map|assumption].
Qed.

Lemma mapped_h s : incl s grid -> h (map f s) = h s.
Proof.
  intros I. unfold h.
  rewrite <- (total_permutation _ _ _ mapped_grid), total_map.
  apply total_ext. intros p P. now rewrite mapped_hit.
Qed.

Lemma mapped_drop i s : In i grid -> incl s grid ->
  drop (f i) (map f s) = map f (drop i s).
Proof.
  intros I. unfold drop. induction s as [|x s IH]; intros V; [reflexivity|].
  assert (X : In x grid) by (apply V; now left).
  assert (U : incl s grid) by (intros y H; apply V; now right).
  cbn [map remove].
  destruct (Nat.eq_dec i x) as [->|N].
  - destruct (Nat.eq_dec (f x) (f x)); [auto|contradiction].
  - destruct (Nat.eq_dec (f i) (f x)) as [E|E].
    + exfalso. apply N. now apply (one_one _ _ F).
    + cbn [map]. now rewrite IH.
Qed.

Lemma mapped_cost s i : incl s grid -> In i s ->
  cost (map f s) (f i) = cost s i.
Proof.
  intros I X. unfold cost.
  rewrite mapped_drop; [|auto|exact I]. rewrite !mapped_h; auto.
  apply (incl_tran (drop_sub i s) I).
Qed.

Lemma mapped_legal s : legal s -> legal (map f s).
Proof.
  intros [D [I H]]. split; [now apply unique_image|]. split.
  - intros p P. apply in_map_iff in P as [x [<- X]]. apply (stays _ _ F);auto.
  - intros p P. apply in_map_iff in P as [x [<- X]]. rewrite mapped_hit; auto.
Qed.

Lemma mapped_complete s : complete s -> complete (map f s).
Proof.
  intros [L H]. split; [now apply mapped_legal|]. intros p P.
  apply (perm_incl _ _ (Permutation_sym mapped_grid)) in P.
  apply in_map_iff in P as [x [<- X]]. destruct (H _ X) as [A|A].
  - left. now apply in_map.
  - right. rewrite mapped_hit; [assumption|exact (proj1 (proj2 L))|assumption].
Qed.

Lemma mapped_step s x : step key s x -> step key (map f s) (f x).
Proof.
  intros [N [L C]].
  assert (I : incl (x::s) grid) by exact (proj1 (proj2 L)).
  assert (X : In x (x::s)) by now left.
  split.
  - intros J. apply in_map_iff in J as [i [E H]].
    assert (i=x) by (apply (one_one _ _ F); [apply I; now right|auto|auto]).
    now subst i.
  - split; [now apply (mapped_legal (x::s))|].
    change (cheapest key (map f (x::s)) (f x)). intros i J.
    apply in_map_iff in J as [j [<- Y]]. unfold earlier.
    rewrite (mapped_cost _ _ I X), (mapped_cost _ _ I Y),
      (same_key _ _ F _ (I _ X)), (same_key _ _ F _ (I _ Y)).
    exact (C j Y).
Qed.

Theorem mapped_walk s u t :
  walk key s u t -> walk key (map f s) (map f u) t.
Proof.
  intros W. induction W as [s L|s x u t L D W IH].
  - apply at_start. now apply mapped_legal.
  - apply (add_dot _ _ (f x)); [now apply mapped_legal|now apply mapped_step|exact IH].
Qed.
End Maps.
Print Assumptions mapped_walk.

(* If a witness exists, descend to a least starting tuple. Every
   permutation of any image is also a valid start, so this least tuple
   is among the sorted representatives visited by the program. *)
Theorem least_start (key : nat -> nat) (rank : list nat -> nat) m K :
  (forall s, length s = m -> legal s ->
    (forall f, symmetry key f ->
     forall v, Permutation (map f s) v -> rank s <= rank v) ->
    forall u t, walk key s u t -> complete u -> length u <= K -> False) ->
  forall u, complete u -> m <= length u -> K < length u.
Proof.
  intros H.
  assert (Reject : forall limit s u t,
      rank s < limit -> length s = m ->
      walk key s u t -> complete u -> length u <= K -> False).
  { induction limit as [|limit IH]; intros s u t Rank L W C Size; [lia|].
    assert (Best : forall f, symmetry key f ->
              forall v, Permutation (map f s) v -> rank s <= rank v).
    { intros f F v P. apply Nat.le_ngt. intro Less.
      pose proof (mapped_walk _ _ F _ _ _ W) as T.
      destruct (walk_reorder _ _ _ _ T _ P) as [u' [U W']].
      apply (IH v u' t); [lia| |exact W'| |].
      - rewrite <- (Permutation_length P), length_map. assumption.
      - apply (perm_complete _ _ U). now apply (mapped_complete _ _ F).
      - rewrite <- (Permutation_length U), length_map. assumption. }
    eapply (H s L); [inversion W;assumption|exact Best|exact W|exact C|exact Size]. }
  intros u C M. apply Nat.nle_gt. intro Len.
  destruct (reach key m (length u-m) u (proj1 C) ltac:(lia)) as [s [v [L [P W]]]].
  apply (Reject (S (rank s)) s v (length u-m)); try assumption; try lia.
  - now apply (perm_complete _ _ P).
  - now rewrite <- (Permutation_length P).
Qed.
