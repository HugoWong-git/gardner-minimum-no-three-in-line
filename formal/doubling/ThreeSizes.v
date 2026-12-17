(* A universal result. The arguments use no search data. *)
From Coq Require Import List ZArith Lia Bool.
Require Import LargeGrid Finite Charges Totals Packing Fill.
Import ListNotations.

Lemma factor_two x : m2 (2*x) = true.
Proof.
  unfold m2. apply Z.eqb_eq. apply Z.mod_divide; [lia|exists x;ring].
Qed.
Lemma factor_four x : m4 (2*(2*x)) = true.
Proof.
  unfold m4. apply Z.eqb_eq. apply Z.mod_divide; [lia|exists x;ring].
Qed.

Lemma enough_points src dst f : NoDup src -> incl src dst ->
   (forall p, In p src -> f p=true) ->
   (Z.of_nat (length src) <= pop dst f)%Z.
Proof.
  intros D I P. unfold pop. apply Nat2Z.inj_le. apply NoDup_incl_length; [exact D|].
  intros p H. apply filter_In. auto.
Qed.
Lemma twice_in a b : incl a b -> incl (map twice a) (map twice b).
Proof.
  intros I p H. apply in_map_iff in H as [x [<- X]].
  apply in_map. now apply I.
Qed.

Theorem nested n s t u : 0<n ->
   legal n s -> legal (2*n) t -> legal (4*n) u ->
   incl (map twice s) t -> incl (map twice t) u ->
   8*length s + 8*length t + 3*length u <= 61*n.
Proof.
  intros N S T U I J.
  assert (P : (Z.of_nat (length (map twice t)) <= pop u even_points)%Z).
  { apply enough_points; [exact (nodup_twice _ (proj1 T))|exact J|].
    intros p H. apply in_map_iff in H as [v [<- _]].
    unfold even_points,twice. cbn [fst snd]. now rewrite !factor_two. }
  assert (Q : (Z.of_nat (length (map twice (map twice s))) <= pop u fourth_points)%Z).
  { apply enough_points.
    - exact (nodup_twice _ (nodup_twice _ (proj1 S))).
    - exact (incl_tran (twice_in _ _ I) J).
    - intros p H. apply in_map_iff in H as [v [<- V]].
      apply in_map_iff in V as [w [<- _]].
      unfold fourth_points,twice. cbn [fst snd]. now rewrite !factor_four. }
  rewrite length_map in P. rewrite !length_map in Q. pose proof (packing _ _ N U). lia.
Qed.

Theorem chain n s : 0<n -> legal n s ->
  exists a b c, incl s a /\ complete n a /\ complete (2*n) b /\ complete (4*n) c /\
     incl (map twice a) b /\ incl (map twice b) c /\
     8*length a + 8*length b + 3*length c <= 61*n.
Proof.
  intros N L. destruct (extend _ _ L) as [a [A I]].
  destruct (extend _ _ (scale _ _ (proj1 A))) as [b [B J]].
  destruct (extend _ _ (scale _ _ (proj1 B))) as [c [C K]].
  replace (2*(2*n)) with (4*n) in C by lia.
  exists a,b,c. do 6 (split; [assumption|]).
  apply nested; [exact N|exact (proj1 A)|exact (proj1 B)|exact (proj1 C)|exact J|exact K].
Qed.

Definition small side :=
  exists dots, complete side dots /\ 36 * length dots <= 61 * side.

Theorem three_sizes n : 0<n -> small n \/ small (2*n) \/ small (4*n).
Proof.
  intros N.
  assert (L:legal n []).
  { split;[constructor|]. split;[intros p H|intros p q r H];contradiction. }
  destruct (chain n [] N L) as [a [b [c [_ [A [B [C [_ [_ E]]]]]]]]].
  destruct (le_dec (36*length a) (61*n)).
  - left. exists a. auto.
  - right. destruct (le_dec (36*length b) (61*(2*n))).
    + left. exists b. auto.
    + right. exists c. split;[assumption|lia].
Qed.
Print Assumptions nested.
Print Assumptions chain.
Print Assumptions three_sizes.
