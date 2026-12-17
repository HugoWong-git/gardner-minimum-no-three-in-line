(* Finite bit sets implemented with ordinary, arbitrary-precision binary
   natural numbers. Every operation below is defined in Coq. *)
From Coq Require Import List Arith Bool Lia NArith ZArith.
Require Import Grid Counting Paths Symmetry Updates.
Import ListNotations.

Fixpoint has (w:N) (i:nat) :=
  match i with
  | 0 => N.odd w
  | S j => match w with N0 => false | Npos _ => has (N.div2 w) j end
  end.
Lemma has_bits w i : has w i = N.testbit w (N.of_nat i).
Proof.
  revert w. induction i as [|i IH]; intro w.
  - cbn [has]. symmetry. apply N.bit0_odd.
  - cbn [has]. destruct w; [symmetry;apply N.bits_0|].
    rewrite IH,N.div2_div,N.div2_bits,Nat2N.inj_succ. reflexivity.
Qed.

Lemma has_union u v i : has (N.lor u v) i = (has u i || has v i).
Proof. rewrite !has_bits. apply N.lor_spec. Qed.
Lemma has_inter u v i : has (N.land u v) i = (has u i && has v i).
Proof. rewrite !has_bits. apply N.land_spec. Qed.
Lemma has_diff u v i : has (N.ldiff u v) i = (has u i && negb (has v i)).
Proof. rewrite !has_bits. apply N.ldiff_spec. Qed.
Lemma has_null i : has 0%N i = false.
Proof. rewrite has_bits. apply N.bits_0. Qed.

Fixpoint pop (fuel:nat) (w:N) : nat :=
  match fuel with
  | O => 0
  | S k =>
    match w with
    | N0 => 0
    | Npos xH => 1
    | Npos (xI j) => S (pop k (Npos j))
    | Npos (xO j) => pop k (Npos j)
    end
  end.
Definition card := pop board_size.
Lemma pop_zero k : pop k 0%N = 0.
Proof. destruct k; reflexivity. Qed.
Lemma pop_succ k w : pop (S k) w = bit (has w 0) + pop k (N.div2 w).
Proof.
  destruct w as [|[j|j|]]; cbn [pop N.div2 has N.odd bit];
     try rewrite pop_zero; reflexivity.
Qed.

Lemma pop_correct k w : pop k w = total (seq 0 k) (fun i => bit (has w i)).
Proof.
  revert w. induction k as [|k IH]; intro w; [reflexivity|].
  rewrite pop_succ,IH. cbn [seq total]. f_equal.
  rewrite <- (seq_shift k 0), total_map. apply total_ext. intros i _.
  rewrite !has_bits,N.div2_div,N.div2_bits,Nat2N.inj_succ. reflexivity.
Qed.

Definition models (w:N) (f:nat->bool) :=
  forall p, In p grid -> has w p = f p.
Lemma card_spec w f :
  models w f -> card w = total grid (fun i => bit (f i)).
Proof.
  intro H. unfold card. rewrite pop_correct. apply total_ext.
  intros i I. now rewrite H.
Qed.

Fixpoint pack (items:list nat) (f:nat->bool) :=
  match items with
  | [] => 0%N
  | p::rest => let w := pack rest f in
               if f p then N.setbit w (N.of_nat p) else w
  end.
Lemma pack_spec items f i :
  has (pack items f) i = true <-> In i items /\ f i = true.
Proof.
  induction items as [|x rest IH]; [rewrite has_null;cbn; intuition discriminate|].
  cbn [pack In]. destruct (f x) eqn:E.
  - destruct (Nat.eq_dec x i) as [->|D].
    + rewrite has_bits,N.setbit_eq. tauto.
    + rewrite has_bits, N.setbit_neq, <- has_bits, IH; [tauto|lia].
  - rewrite IH. split; [tauto|]. intros [[->|I] K]; [congruence|auto].
Qed.
Lemma pack_models f : models (pack grid f) f.
Proof. intros p I. apply eq_true_iff_eq. rewrite pack_spec. tauto. Qed.

(* Cache the coordinates once for the board sites. *)
Record point := point_data { number:nat; label:Z; col:Z; row:Z }.
Definition info p := point_data p (Z.of_nat p) (X p) (Y p).
Definition on_pair (a b p:point) :=
  let det := ((col a-col p)*(row b-row p) - (col b-col p)*(row a-row p))%Z in
  Z.eqb det 0 &&
  negb (Z.eqb (label a) (label b) || Z.eqb (label p) (label a) || Z.eqb (label p) (label b)).
Lemma on_pair_spec a b p : on_pair (info a) (info b) (info p) = edge p a b.
Proof.
  unfold on_pair,edge,area. cbn [info col row label].
  apply eq_true_iff_eq. rewrite !andb_true_iff,!negb_true_iff,!orb_false_iff,
    !Z.eqb_neq,!Nat.eqb_neq. intuition lia.
Qed.

Fixpoint line_mask (items:list point) a b : N :=
  match items with
  | [] => 0%N
  | p::rest => let w := line_mask rest a b in
               if on_pair a b p then N.setbit w (N.of_nat (number p)) else w
  end.
Lemma cached_line items a b :
  line_mask (map info items) (info a) (info b) = pack items (fun p => edge p a b).
Proof.
  induction items as [|x rest IH]; [reflexivity|].
  cbn [map pack line_mask]. rewrite on_pair_spec, IH. reflexivity.
Qed.
Definition memo {A:Type} (f:nat->A) (d:A) : nat->A :=
  let vs := map f grid in fun i => nth i vs d.
Lemma memo_spec {A} (f:nat->A) d i : In i grid -> memo f d i = f i.
Proof.
  intro I. unfold memo,grid in *. apply in_seq in I.
  rewrite (nth_indep _ _ (f 0)); [|rewrite length_map,length_seq;lia].
  rewrite map_nth,seq_nth; [reflexivity|lia].
Qed.
Definition board_lines :=
  let ps := map info grid in
  let col_lines := fun a => map (line_mask ps a) ps in
  let all := map col_lines ps in
  fun a => let xs := nth a all [] in fun b => nth b xs 0%N.

Definition line_correct (line:nat->nat->N) :=
  forall a b, In a grid -> In b grid ->
    models (line a b) (fun p => edge p a b).
Lemma board_lines_spec : line_correct board_lines.
Proof.
  intros a b A B. unfold board_lines. cbv zeta.
  rewrite !map_map.
  assert (E : forall (Q:Type) (f:nat->Q) d i, In i grid -> nth i (map f grid) d = f i).
  { intros. now apply memo_spec. }
  rewrite E by assumption. rewrite map_map, E by assumption. rewrite cached_line. apply pack_models.
Qed.
Print Assumptions board_lines_spec.
