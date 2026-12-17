(* The eight square transformations used in the triangle program. *)
From Coq Require Import List Arith Bool Lia ZArith Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry.
Import ListNotations.

Definition distance2 p :=
  Z.to_nat (((2*X p-max_coord)^2 + (2*Y p-max_coord)^2)%Z).
Definition turn (j:nat) (x y:Z) : Z*Z :=
  match j with
  | 0 => (x,y) | 1 => (y,max_coord-x)%Z | 2 => (max_coord-x,max_coord-y)%Z
  | 3 => (max_coord-y,x)%Z | 4 => (x,max_coord-y)%Z
  | 5 => (max_coord-y,max_coord-x)%Z | 6 => (max_coord-x,y)%Z | _ => (y,x)
  end.
Definition image j p :=
  let '(x,y) := turn j (X p) (Y p) in Z.to_nat (x+(Z.of_nat board_side)*y).
Definition inverse (j:nat) := match j with 1 => 3 | 3 => 1 | _ => j end.

Definition check_site j p :=
  let z := image j p in
  let '(x,y) := turn j (X p) (Y p) in
  (z <? board_size) && (image (inverse j) z =? p) &&
  Z.eqb (X z) x && Z.eqb (Y z) y && (distance2 z =? distance2 p).

(* 8*board_size small point checks. Incidence for every triple is proved
   symbolically below. *)
Lemma square_table : forallb (fun j => forallb (check_site j) grid) (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma site_properties j p : j < 8 -> In p grid ->
  In (image j p) grid /\ image (inverse j) (image j p) = p /\
  X (image j p) = fst (turn j (X p) (Y p)) /\
  Y (image j p) = snd (turn j (X p) (Y p)) /\
  distance2 (image j p) = distance2 p.
Proof.
  intros J P. pose proof square_table as V. rewrite forallb_forall in V.
  specialize (V j ltac:(apply in_seq;lia)). rewrite forallb_forall in V.
  specialize (V p P). unfold check_site in V.
  destruct (turn j (X p) (Y p)) as [x y]. cbn [fst snd].
  rewrite !andb_true_iff, !Nat.eqb_eq, !Z.eqb_eq, Nat.ltb_lt in V.
  split; [apply tiny;tauto|tauto].
Qed.

Local Opaque grid.
Lemma mapped_area j p a b : j<8 -> In p grid -> In a grid -> In b grid ->
  area (image j p) (image j a) (image j b) =
  if j <? 4 then area p a b else (-area p a b)%Z.
Proof.
  intros J P A B.
  destruct (site_properties _ _ J P) as [_ [_ [PX [PY _]]]].
  destruct (site_properties _ _ J A) as [_ [_ [AX [AY _]]]].
  destruct (site_properties _ _ J B) as [_ [_ [BX [BY _]]]].
  unfold area. rewrite PX,PY,AX,AY,BX,BY.
  destruct j as [|[|[|[|[|[|[|[|j]]]]]]]]; try lia;
    cbn [turn fst snd Nat.ltb Nat.leb]; ring.
Qed.

Theorem square_symmetry j : j<8 -> symmetry distance2 (image j).
Proof.
  intros J.
  assert (I : injective_on (image j) grid).
  { intros p q P Q E.
    destruct (site_properties _ _ J P) as [_ [A _]].
    destruct (site_properties _ _ J Q) as [_ [B _]]. congruence. }
  constructor.
  - intros p P. exact (proj1 (site_properties _ _ J P)).
  - exact I.
  - intros p a b P A B. rewrite !edge_spec, (mapped_area _ _ _ _ J P A B).
    assert (M : area p a b = 0%Z <->
        (if j <? 4 then area p a b else (-area p a b)%Z) = 0%Z).
    { destruct (j <? 4); lia. }
    rewrite <- M.
    assert (E : forall u v, In u grid -> In v grid ->
              (image j u <> image j v <-> u <> v)).
    { intros u v U V. split; [congruence|intros D C; apply D; now apply I]. }
    rewrite (E _ _ A B), (E _ _ P A), (E _ _ P B). reflexivity.
  - intros p P. pose proof (site_properties _ _ J P). tauto.
Qed.

Print Assumptions square_symmetry.
