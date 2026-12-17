(* The rounded projection and line filters in threshold.cpp. *)
From Coq Require Import List Arith Lia Bool.
Require Import Grid Counting Paths Bounds Lines Updates.
Import ListNotations.
Local Opaque grid h hit edge.

(* Start with an upper bound on the sum of deletion costs of the
   tracked dots. Add twice a bound on the next gain at every step. *)
Definition grow r w := w + 2*(w/(r-1)).
Fixpoint optimistic t r w :=
  match t with
  | 0 => w
  | S u => optimistic u (S r) (grow r w)
  end.

Lemma grow_mono r w z : w <= z -> grow r w <= grow r z.
Proof.
  intros L. unfold grow. apply Nat.add_le_mono; [assumption|].
  apply Nat.mul_le_mono_l. now apply Nat.Div0.div_le_mono.
Qed.
Lemma optimistic_ge t : forall r w, w <= optimistic t r w.
Proof.
  induction t as [|t IH]; intros r w; cbn [optimistic]; [lia|].
  eapply Nat.le_trans; [|apply IH]. unfold grow. lia.
Qed.

(* For each entry in the inverse table, a scan can stop as soon
   as the nondecreasing update reaches the next target. *)
Fixpoint scan r v w fuel :=
  match fuel with
  | 0 => w
  | S rest => if v <=? grow r w then w else scan r v (S w) rest
  end.
Lemma scan_ge r v fuel : forall w, w <= scan r v w fuel.
Proof.
  induction fuel as [|fuel IH]; intros w; cbn [scan]; [lia|].
  destruct (_ <=? _); [lia|]. specialize (IH (S w)). lia.
Qed.
Lemma scan_spec r v fuel : forall w y, v <= w+fuel -> w <= y ->
  (scan r v w fuel <= y <-> v <= grow r y).
Proof.
  induction fuel as [|fuel IH]; intros w y T A; cbn [scan].
  - unfold grow. lia.
  - destruct (v <=? grow r w) eqn:G.
    + apply Nat.leb_le in G. pose proof (grow_mono r _ _ A). lia.
    + apply Nat.leb_gt in G. destruct (Nat.eq_dec w y) as [E|N].
      * subst y. pose proof (scan_ge r v fuel (S w)). lia.
      * apply IH; lia.
Qed.

Fixpoint need t r v :=
  match t with
  | 0 => v
  | S u => let a := need u (S r) v in scan r a 0 a
  end.

Theorem least_required t : forall r v w,
  need t r v <= w <-> v <= optimistic t r w.
Proof.
  induction t as [|t IH]; intros r v w; cbn [need optimistic].
  - reflexivity.
  - rewrite <- IH. apply scan_spec; lia.
Qed.

Theorem rounded_growth key s u t : walk key s u t ->
  forall R w fuel, NoDup R -> incl R s -> 2 <= length R ->
  mass s R <= w -> t <= fuel ->
  w + 2*(h u - h s) <= optimistic fuel (length R) w.
Proof.
  intros P. induction P as [s L|s x u t L D P IH]; intros R w fuel Nd I Len M T.
  - rewrite Nat.sub_diag. pose proof (optimistic_ge fuel (length R) w). lia.
  - destruct fuel as [|fuel]; [lia|]. cbn [optimistic].
    destruct (projected_step key s x R D Nd I) as [A B].
    assert (G : delta s x <= w/(length R-1)).
    { apply Nat.div_le_lower_bound; lia. }
    assert (N : NoDup (x::R)).
    { constructor; [intros H; apply (proj1 D); auto|assumption]. }
    assert (IR : incl (x::R) (x::s)).
    { apply incl_cons; [now left|now apply incl_tl]. }
    specialize (IH (x::R) (grow (length R) w) fuel N IR
       ltac:(cbn [length];lia) ltac:(unfold grow;lia) ltac:(lia)).
    cbn [length] in IH.
    pose proof (h_le _ _ (walk_incl _ _ _ _ P)).
    pose proof (h_le _ _ (incl_tl x (incl_refl s))).
    unfold delta in G. unfold grow in IH |- *. lia.
Qed.

Theorem rounded_window key s x u t K R :
  step key s x -> walk key (x::s) u t -> complete u -> length u <= K ->
  NoDup R -> incl R s -> 2 <= length R ->
  let r := length R in let w := mass s R in let g := delta s x in
  g <= w/(r-1) /\
  need (K-S (length s)) (S r) (w+2*(board_size-K-h s)) <= w+2*g.
Proof.
  intros D W C Len Nd I L. cbn zeta.
  destruct (projected_step _ _ _ _ D Nd I) as [A B]. split.
  - apply Nat.div_le_lower_bound; lia.
  - apply least_required.
    assert (N : NoDup (x::R)).
    { constructor; [intros H; apply (proj1 D); auto|assumption]. }
    assert (IR : incl (x::R) (x::s)).
    { apply incl_cons; [now left|now apply incl_tl]. }
    pose proof (walk_len _ _ _ _ W) as V. cbn [length] in V.
    pose proof (complete_count _ C) as F.
    eapply Nat.le_trans;
      [|apply (rounded_growth _ _ _ _ W (x::R) _ (K-S (length s)) N IR ltac:(cbn [length];lia) B ltac:(lia))].
    unfold delta. lia.
Qed.

(* A new loss charged to i is possible only on the line from i to x. *)
Definition other_sites x i := total grid (fun p => bit (edge p x i)).
Lemma line_limit s x i : ~ In x s -> legal (x::s) -> In i s ->
  cost (x::s) i <= cost s i + other_sites x i.
Proof.
  intros N L I. rewrite !cost_loss. unfold other_sites. rewrite <- total_plus.
  apply total_le. intros p _. unfold loss.
  rewrite (without_update _ _ _ _ N L I), hit_update.
  unfold bit. destruct (edge p x i), (ray s x p),
    (hit s p), (hit (drop i s) p); cbn; lia.
Qed.

Theorem line_filter key s x i lo : step key s x -> In i s -> lo <= delta s x ->
  lo <= cost s i + other_sites x i /\
  (lo = cost s i + other_sites x i -> key x <= key i).
Proof.
  intros [N [L C]] I T. specialize (C i (or_intror I)). unfold earlier in C.
  assert (E : cost (x::s) x = delta s x).
  { unfold cost,delta. now rewrite drop_cons. }
  pose proof (line_limit _ _ _ N L I). lia.
Qed.

Print Assumptions least_required.
Print Assumptions rounded_growth.
Print Assumptions rounded_window.
Print Assumptions line_filter.
