(* An independent, direct proof for boards invariant under all eight
   symmetries of the square. No search results are read from outside Coq. *)
From Coq Require Import List Arith Bool Lia NArith Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry Square
  IntegerBound Pairs Lines Updates Masks Scan.
Import ListNotations.

Definition full_symmetry s :=
  forall p, In p s -> forall j, j < 8 -> In (image j p) s.
Definition images_of p := map (fun j => image j p) (seq 0 8).
Definition groups := map (fun p => nodup Nat.eq_dec (images_of p))
  (filter (fun p => p =? orbit_key p) grid).

Fixpoint unique {A:Type} (dec:forall x y:A,{x=y}+{x<>y}) (s:list A) :=
  match s with
  | [] => true
  | x::t => if in_dec dec x t then false else unique dec t
  end.
Lemma unique_sound {A:Type} dec (s:list A) :
  unique dec s = true -> NoDup s.
Proof.
  induction s as [|x s IH]; cbn [unique]; [constructor|].
  destruct (in_dec dec x s); [discriminate|]. intros H. constructor;auto.
Qed.

(* Check this small partition independently of its construction. *)
Lemma partition_test :
  unique Nat.eq_dec (concat groups) = true /\
  forallb (is_dot (concat groups)) grid = true /\
  forallb (fun b => forallb (fun p => forallb (is_dot (images_of p)) b) b)
          groups = true.
Proof. vm_compute. auto. Qed.

Local Opaque grid groups is_dot hit.
Lemma monochrome s b : full_symmetry s -> In b groups ->
  filter (is_dot s) b = [] \/ filter (is_dot s) b = b.
Proof.
  intros F B.
  destruct (existsb (is_dot s) b) eqn:E.
  - right. apply existsb_exists in E as [p [P D]]. apply dot_spec in D.
    destruct partition_test as [_ [_ V]].
    rewrite forallb_forall in V. specialize (V b B).
    rewrite forallb_forall in V. specialize (V p P).
    rewrite forallb_forall in V.
    assert (H : forall q, In q b -> is_dot s q = true).
    { intros q Q. specialize (V q Q). apply dot_spec in V.
      apply in_map_iff in V as [j [<- J]]. apply in_seq in J.
      apply dot_spec. apply (F p D j). lia. }
    clear V P B. induction b as [|x b IH]; [reflexivity|].
    cbn [filter]. rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
    intros y Y. apply H. now right.
  - left. destruct (filter (is_dot s) b) as [|p t] eqn:H; [reflexivity|].
    assert (I : In p (filter (is_dot s) b)) by (rewrite H;now left).
    apply filter_In in I. assert (existsb (is_dot s) b = true).
    { apply existsb_exists. exists p. exact I. } congruence.
Qed.

Lemma regroup s : legal s ->
  Permutation s (filter (is_dot s) (concat groups)).
Proof.
  intros [N [I _]]. destruct partition_test as [A [B _]].
  apply NoDup_Permutation; [exact N|apply NoDup_filter; now apply (unique_sound Nat.eq_dec)|].
  intro p. rewrite filter_In, dot_spec. split; [|tauto]. intro P. split; [|assumption].
  rewrite forallb_forall in B. apply dot_spec. apply B,I,P.
Qed.

(* Union of the masks of all lines, with the two endpoints removed.
   Every directed pair occurs. The diagonal entries are empty. *)
Definition union_rows (lines:table) s xs :=
  fold_right (fun x a => N.lor (star lines s x) a) 0%N xs.
Lemma union_models lines s xs :
  line_correct lines -> incl s grid -> incl xs grid ->
  models (union_rows lines s xs) (fun p => existsb (fun x => ray s x p) xs).
Proof.
  intros L I U p P. unfold union_rows. induction xs as [|x xs IH].
  - apply has_null.
  - cbn [fold_right existsb]. rewrite has_union.
    rewrite (star_correct lines L s x I (U x (or_introl eq_refl)) p P).
    rewrite IH; [reflexivity|]. intros y Y. apply U. now right.
Qed.
Definition passes (lines:table) s :=
  let m := union_rows lines s s in
  if existsb (has m) s then false
  else forallb (fun p => is_dot s p || has m p) grid.

Lemma passes_spec lines s :
  line_correct lines -> NoDup s -> incl s grid ->
  (passes lines s = true <-> complete s).
Proof.
  intros L N I. unfold passes. cbv zeta.
  pose proof (union_models lines s s L I I) as H.
  change (models (union_rows lines s s) (hit s)) in H.
  destruct (existsb (has (union_rows lines s s)) s) eqn:E.
  - split; [discriminate|]. intros [[_ [_ J]] _].
    apply existsb_exists in E as [p [P V]]. now rewrite (H p (I p P)), (J p P) in V.
  - rewrite forallb_forall. split.
    + intro V. split.
      * split; [assumption|]. split; [assumption|].
        intros p P. destruct (hit s p) eqn:D; [|reflexivity].
        assert (existsb (has (union_rows lines s s)) s = true).
        { apply existsb_exists. exists p. split; [assumption|now rewrite (H p (I p P))]. }
        congruence.
      * intros p P. specialize (V p P). now rewrite orb_true_iff, dot_spec, (H p P) in V.
    + intros [_ C] p P. rewrite orb_true_iff, dot_spec, (H p P). auto.
Qed.

Fixpoint enumerate (lines:table) k bs s : list (list nat) :=
  match bs with
  | [] => if passes lines s then [s] else []
  | b::rest =>
    enumerate lines k rest s ++
      (if length (s++b) <=? k then enumerate lines k rest (s++b) else [])
  end.

Lemma exhaustive lines k u bs s :
  line_correct lines -> full_symmetry u -> incl bs groups ->
  let t := s ++ filter (is_dot u) (concat bs) in
  complete t -> length t <= k -> In t (enumerate lines k bs s).
Proof.
  intros L F. revert s. induction bs as [|b bs IH]; intros s I; cbv zeta.
  - cbn [concat filter enumerate]. rewrite app_nil_r. intros C _.
    destruct (proj1 C) as [N [G _]].
    rewrite (proj2 (passes_spec _ _ L N G) C). now left.
  - cbn [concat enumerate]. rewrite filter_app, app_assoc.
    assert (R : incl bs groups) by (intros y Y;apply I;now right).
    destruct (monochrome u b F (I b (or_introl eq_refl))) as [A|A]; rewrite A.
    + rewrite app_nil_r. intros C M. apply in_or_app. left. now apply IH.
    + intros C M. apply in_or_app. right.
      assert (P : length (s++b) <= k) by (rewrite length_app in M; lia).
      rewrite (proj2 (Nat.leb_le _ _) P). now apply IH.
Qed.

Definition representatives lines k := enumerate lines k groups [].
Theorem no_omissions lines k s :
  line_correct lines -> complete s -> full_symmetry s -> length s <= k ->
  exists t, In t (representatives lines k) /\ Permutation s t.
Proof.
  intros L C F M. pose proof (regroup _ (proj1 C)) as P.
  eexists. split; [|exact P].
  apply (exhaustive lines k s groups [] L F (incl_refl _)).
  - now apply (perm_complete s).
  - cbn [app]. now rewrite <- (Permutation_length P).
Qed.
Print Assumptions no_omissions.

(* A canonical description for detecting duplicate sets. *)
Definition normalize s := filter (is_dot s) grid.
Lemma normalize_same s t : Permutation s t -> normalize s = normalize t.
Proof.
  intro P. unfold normalize.
  assert (E : forall x, is_dot s x = is_dot t x).
  { intro x. apply eq_true_iff_eq. rewrite !dot_spec.
    split; [apply (perm_incl _ _ P)|apply (perm_incl _ _ (Permutation_sym P))]. }
  generalize grid. intro xs. induction xs as [|x xs IH]; [reflexivity|].
  cbn [filter]. now rewrite E, IH.
Qed.

Definition winner_test lines k s :=
  (length s =? k) && unique Nat.eq_dec s &&
  forallb (fun p => p <? board_size) s &&
  forallb (fun p => forallb (is_dot s) (images_of p)) s &&
  passes lines s.
Lemma winner_sound lines k s :
  line_correct lines -> winner_test lines k s = true ->
  length s = k /\ complete s /\ full_symmetry s.
Proof.
  intros L V. unfold winner_test in V.
  rewrite !andb_true_iff, Nat.eqb_eq in V.
  destruct V as [[[[M D] G] F] T]. rewrite forallb_forall in G,F.
  assert (I : incl s grid) by (intros p P;apply tiny;apply Nat.ltb_lt,G,P).
  split; [exact M|]. split.
  - exact (proj1 (passes_spec _ _ L (unique_sound _ _ D) I) T).
  - intros p P j J. specialize (F p P). rewrite forallb_forall in F.
    apply dot_spec,F. unfold images_of. apply in_map_iff. exists j. split; [reflexivity|apply in_seq;lia].
Qed.

Definition count_checked lines k amount :=
  let xs := representatives lines k in
  (length xs =? amount) &&
  unique (list_eq_dec Nat.eq_dec) (map normalize xs) &&
  forallb (winner_test lines k) xs.

(* Every row really attains k, different rows denote different placements,
   and every solution of size at most k occurs up to a permutation of dots. *)
Definition classification k amount :=
  exists xs : list (list nat),
    length xs = amount /\ NoDup (map normalize xs) /\
    (forall s, In s xs -> length s = k /\ complete s /\ full_symmetry s) /\
    (forall s, complete s -> full_symmetry s -> length s <= k ->
      exists t, In t xs /\ Permutation s t).

Theorem count_correct lines k amount :
  line_correct lines -> count_checked lines k amount = true ->
  classification k amount.
Proof.
  intros L V. unfold count_checked in V. cbv zeta in V.
  rewrite !andb_true_iff, Nat.eqb_eq, forallb_forall in V.
  destruct V as [[A U] F]. exists (representatives lines k).
  split; [exact A|]. split; [now apply (unique_sound (list_eq_dec Nat.eq_dec))|].
  split.
  - intros s S. exact (winner_sound _ _ _ L (F s S)).
  - intros s. exact (no_omissions _ _ _ L).
Qed.

Theorem classification_minimum k amount :
  classification k amount -> 0 < amount ->
  (exists s, length s = k /\ complete s /\ full_symmetry s) /\
  (forall s, complete s -> full_symmetry s -> k <= length s).
Proof.
  intros [xs [A [_ [F H]]]] P. split.
  - destruct xs as [|x xs]; [cbn in A;lia|].
    exists x. apply F. now left.
  - intros s C S. destruct (Nat.le_gt_cases (length s) k) as [M|M]; [|lia].
    destruct (H s C S M) as [t [T Q]]. rewrite (Permutation_length Q).
    specialize (F t T). lia.
Qed.
Print Assumptions count_correct.
Print Assumptions classification_minimum.
