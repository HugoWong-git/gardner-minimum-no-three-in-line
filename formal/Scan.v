(* An executable decision procedure in Coq. The proof is one-sided:
   rejection must exclude every solution. Performance is not assumed. *)
From Coq Require Import List Arith Lia Bool NArith.
Require Import Grid Counting Paths Bounds Reduction Lines Updates IntegerBound Pairs Masks.
Import ListNotations.
Local Opaque h grid once hit.

Definition table := nat -> nat -> N.
Definition keys_ok (keys:nat->nat) := forall i, In i grid -> keys i = orbit_key i.
Definition star (lines:table) s x :=
  let row := lines x in fold_right (fun i a => N.lor (row i) a) 0%N s.
Definition new_single (u c a:N) := N.lor (N.ldiff u a) (N.ldiff a c).

Section Scan.
Variable lines: table.
Variable keys: nat->nat.
Hypothesis good: line_correct lines.
Hypothesis ranks: keys_ok keys.

Lemma star_correct s x : incl s grid -> In x grid ->
  models (star lines s x) (ray s x).
Proof.
  intros I X p P. unfold star,ray. induction s as [|i s IH]; cbn [fold_right existsb].
  - apply has_null.
  - rewrite has_union, (good x i X (I i (or_introl eq_refl)) p P).
    now rewrite IH by (intros j J; apply I;now right).
Qed.

Lemma advance s x u c :
  legal s -> ~ In x s -> legal (x::s) ->
  models u (once s) -> models c (hit s) ->
  let a := star lines s x in
  models (N.lor c a) (hit (x::s)) /\
  models (new_single u c a) (once (x::s)) /\
  card (N.ldiff a c) = delta s x.
Proof.
  intros L X A U C a.
  assert (M : models a (ray s x)).
  { apply star_correct; [exact (proj1 (proj2 L))|].
    apply (proj1 (proj2 A)). now left. }
  split.
  - intros p P. rewrite has_union,hit_update,(C p P),(M p P). reflexivity.
  - split.
    + intros p P. unfold new_single.
      rewrite has_union,!has_diff,(single_update _ _ p L X A),(M p P),(C p P),(U p P).
      reflexivity.
    + unfold delta. rewrite gain_h. rewrite Nat.add_comm,Nat.add_sub.
      unfold card. rewrite pop_correct. apply total_ext. intros p P.
      unfold gain. rewrite has_diff,hit_update,(C p P),(M p P).
      destruct (ray s x p), (hit s p); reflexivity.
Qed.

Lemma h_correct s c : models c (hit s) -> card c = h s.
Proof. apply card_spec. Qed.
Lemma e_correct s u : models u (once s) -> card u = e s.
Proof. apply card_spec. Qed.

Definition cheapest_test s x g u :=
  forallb (fun i =>
   let cost_i := card (N.land u (star lines (x::s) i)) in
   (g <? cost_i) || ((g =? cost_i) && (keys x <=? keys i))) s.

Lemma cheapest_correct s x u :
  step orbit_key s x -> models u (once (x::s)) ->
  cheapest_test s x (delta s x) u = true.
Proof.
  intros [N [L C]] U.
  pose proof (proj1 (proj2 L)) as I.
  unfold cheapest_test. apply forallb_forall. intros i J.
  assert (K : In i (x::s)) by now right.
  assert (Z : card (N.land u (star lines (x::s) i)) = cost (x::s) i).
  { rewrite (ray_cost _ _ L K). apply card_spec. intros p P.
    now rewrite has_inter,(U p P),(star_correct _ _ I (I _ K) p P). }
  assert (D : cost (x::s) x = delta s x).
  { unfold cost, delta. now rewrite drop_cons. }
  cbv zeta. rewrite Z,orb_true_iff,andb_true_iff,Nat.ltb_lt,Nat.eqb_eq,Nat.leb_le,
     (ranks _ (I _ K)),(ranks _ (I _ (or_introl eq_refl))), <- D.
  exact (C i K).
Qed.

(* If a gain satisfies the optimistic test, the function below cannot
   skip it. The second argument is a cap on work, not a premise. *)
Fixpoint first (test:nat->bool) (fuel j:nat) : nat :=
  match fuel with
  | 0 => j
  | S k => if test j then j else first test k (S j)
  end.
Lemma first_safe test fuel g : test g = true -> forall j, j<=g -> first test fuel j<=g.
Proof.
  intro T. induction fuel as [|fuel IH]; intros j L; [assumption|].
  cbn [first]. destruct (test j) eqn:A; [assumption|].
  apply IH. destruct (Nat.eq_dec j g); [congruence|lia].
Qed.

Definition threshold K m h0 e0 :=
  first (fun g => board_size-K <=? h0+g+future (K-S m) (S m) (Nat.min board_size (e0+g)))
        (limit m e0) 0.
Lemma threshold_safe K s g : can_gain K s g ->
  threshold K (length s) (h s) (e s) <= g.
Proof.
  intros C. unfold threshold. apply first_safe; [|lia].
  apply Nat.leb_le. exact C.
Qed.

(* True means that this prefix is rejected. A full prefix is always
   retained. A step runs the cheap tests before the cost comparisons. *)
Definition child (next:list nat->N->N->bool) K s c u lo hi x :=
  if has c x || is_dot s x then true else
  let a := star lines s x in
  let g := card (N.ldiff a c) in
  if (g <? lo) || (hi <? g) then true else
  let v := new_single u c a in
  let q := card v in
  let m := S (length s) in
  if (2*q <? m*g) || (card c+g+future (K-m) m q <? board_size-K) then true else
  if cheapest_test s x g v then next (x::s) (N.lor c a) v else true.

Lemma child_safe next K s x c u :
  legal s -> models c (hit s) -> models u (once s) ->
  step orbit_key s x -> integer_ok K s x ->
  child next K s c u (threshold K (length s) (card c) (card u))
       (limit (length s) (card u)) x = true ->
  next (x::s) (N.lor c (star lines s x)) (new_single u c (star lines s x)) = true.
Proof.
  intros L C U D [G [Y [E B]]].
  destruct D as [X [A J]].
  pose proof (proj1 (proj2 A) _ (or_introl eq_refl)) as P.
  assert (H : hit s x = false).
  { destruct (hit s x) eqn:V; [|reflexivity].
    apply (hit_mono _ _ _ (incl_tl x (incl_refl s))) in V.
    rewrite (proj2 (proj2 A) x (or_introl eq_refl)) in V. discriminate. }
  assert (I : is_dot s x = false).
  { destruct (is_dot s x) eqn:Z; [apply dot_spec in Z; contradiction|reflexivity]. }
  destruct (advance _ _ _ _ L X A U C) as [M [N R]].
  assert (D : step orbit_key s x) by (unfold step;auto).
  pose proof (cheapest_correct _ _ _ D N) as W.
  unfold enough in E. cbn [length] in E.
  assert (F : h (x::s) = h s + delta s x).
  { pose proof (h_le _ _ (incl_tl x (incl_refl s))). unfold delta. lia. }
  rewrite F in E.
  unfold child. cbv zeta. rewrite (C _ P), H,I,R,(h_correct _ _ C),(e_correct _ _ U),
    (e_correct _ _ N),W.
  rewrite (proj2 (Nat.ltb_ge _ _) (threshold_safe _ _ _ Y)),
    (proj2 (Nat.ltb_ge _ _) G),(proj2 (Nat.ltb_ge _ _) B),
    (proj2 (Nat.ltb_ge _ _) E).
  exact (fun Q => Q).
Qed.

Fixpoint scan fuel K s c u :=
  let m := length s in
  let hv := card c in
  if m+hv <? board_size then
    match fuel with
    | 0 => true
    | S t =>
      let ev := card u in
      let lo := threshold K m hv ev in
      let hi := limit m ev in
      forallb (child (scan t K) K s c u lo hi) grid
    end
  else false.

Lemma retained_size K s : retained_pair K s -> length s <= K.
Proof. intros P. induction P; cbn [length] in *; lia. Qed.

Theorem scan_sound fuel K s c u :
  K<=length s+fuel -> models c (hit s) -> models u (once s) ->
  scan fuel K s c u = true -> ~retained_pair K s.
Proof.
  intros Size C U Yes P. revert fuel c u Size C U Yes.
  induction P as [s F L|s x L D A P IH]; intros fuel c u Size C U Yes.
  - pose proof (complete_count _ F).
    destruct fuel; cbn [scan] in Yes; rewrite (h_correct _ _ C),
      (proj2 (Nat.ltb_ge (length s+h s) board_size) ltac:(lia)) in Yes; discriminate.
  - destruct fuel as [|t].
    + pose proof (retained_size _ _ P). cbn [length] in *. lia.
    + cbn [scan] in Yes.
      destruct (length s+card c <? board_size) eqn:W; [|discriminate].
      apply forallb_forall with (x:=x) in Yes.
      * destruct (advance _ _ _ _ L (proj1 D) (proj1 (proj2 D)) U C) as [M [N _]].
        eapply (IH t _ _ ltac:(cbn [length];lia) M N).
        exact (child_safe _ _ _ _ _ _ L C U D A Yes).
      * apply (proj1 (proj2 (proj1 (proj2 D)))). now left.
Qed.
End Scan.
Print Assumptions scan_sound.
