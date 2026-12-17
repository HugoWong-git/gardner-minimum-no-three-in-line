(* Move the entire middle band, keeping odd rows too. These additional
   points use row capacity even though they lie off the counted color.
   The band has width m. The target grid has side n, possibly below 4p. *)
From Coq Require Import ZArith Lia List Bool.
Require Import LargeGrid Finite Charges Packing Fill ThreeSizes Lift Average Checker Transfer FarRows.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Definition band p m (x:point) := (p<?fst x) && (fst x<=?p+m).
Definition carry p m s := map (shift p) (filter (band p m) s).
Definition other p m (x:point) := band p m x && oddlevel (snd x).
Definition oddpart p m s := filter (other p m) s.
Definition evenpart p m s := filter (fun x=>band p m x && m2 (snd x)) s.
Definition fits_grid n (x:point) := (fst x<=?z n) && (snd x<=?z n).
Definition clipped p t n := filter (fits_grid n) (seed p t).

Lemma clip_ok p t n : goodprime p -> legal n (clipped p t n).
Proof.
  intro P. destruct (seed_ok p t P) as [[D [I A]] _].
  split;[apply NoDup_filter;assumption|]. split.
  - intros x X. apply filter_In in X as [X F]. unfold fits_grid in F.
    rewrite andb_true_iff,!Z.leb_le in F. specialize (I x X). unfold inside in *. lia.
  - intros x y w X Y W. apply filter_In in X,Y,W.
    now apply A;tauto.
Qed.
Lemma carry_ok p m n s : 2*m<=z n -> legal n s -> legal n (carry p m s).
Proof.
  intros P [D [I A]].
  assert (T:forall x,In x (filter (band p m) s)-> In x s /\ p<fst x<=p+m).
  { intros x H. apply filter_In in H as [G F]. unfold band in F.
    rewrite andb_true_iff,Z.ltb_lt,Z.leb_le in F. tauto. }
  unfold carry. split.
  - apply distinct_map;[now apply NoDup_filter|]. intros x y _ _. apply shift_inj.
  - split.
    + intros x H. apply in_map_iff in H as [u [<- U]]. destruct (T u U) as [B C].
      specialize (I u B). unfold inside,shift in *. cbn [fst snd] in *. lia.
    + intros x y w H K J. apply in_map_iff in H as [u [<- U]].
      apply in_map_iff in K as [v [<- V]]. apply in_map_iff in J as [r [<- R]].
      intros B C E. specialize (A u v r (proj1 (T u U)) (proj1 (T v V)) (proj1 (T r R))
        ltac:(congruence) ltac:(congruence) ltac:(congruence)).
      replace (area (shift p u) (shift p v) (shift p r)) with (2*area u v r)
        by (unfold area,shift;cbn [fst snd];ring). lia.
Qed.

Lemma band_size p m n a : 0<=p -> 0<=m -> p+m<=z n -> legal n a ->
  z (length a)<=2*(z n-m)+z (length (oddpart p m a))+z (length (evenpart p m a)).
Proof.
  intros P M H L. set (w:=fun i=>bit (i<=?p)+1-bit (i<=?p+m)).
  assert (V:forall i,0<=w i).
  { intros i. unfold w,bit. destruct (i<=?p),(i<=?p+m);lia. }
  pose proof (weighted_family _ _ _ w (levels n)
    L fixed_column V ltac:(intros x G;apply level_ok;unfold inside in G;lia)) as C.
  assert (D:total (levels n) w=z n-m).
  { unfold w. rewrite sum_sub,sum_add,sum_const,levels_len,!upto by lia. lia. }
  rewrite D in C.
  assert (E:total a (fun _=>1)=total a (fun x=>w (fst x)+
    bit (other p m x)+bit (band p m x && m2 (snd x)))).
  { apply sum_ext. intros x _. unfold w,other,band,oddlevel,bit.
    destruct (m2 (snd x));destruct (p<?fst x) eqn:X;destruct (fst x<=?p) eqn:Y;
      destruct (fst x<=?p+m) eqn:Z;try reflexivity;
      first [apply Z.ltb_lt in X|apply Z.ltb_ge in X];
      first [apply Z.leb_le in Y|apply Z.leb_gt in Y];
      first [apply Z.leb_le in Z|apply Z.leb_gt in Z];lia. }
  rewrite sum_const,!sum_add in E.
  unfold oddpart,evenpart. rewrite !sum_filter. unfold point in *. lia.
Qed.

Lemma into_color p m k a d : 0<=p -> 0<=m -> p+m<=z (2*k) ->
  legal (2*k) a -> legal (2*k) d -> incl (carry p m a) d ->
  2*z (length a)+z (length d)<=6*z (2*k)-4*m+2*z (length (oddpart p m a))+pop d mono.
Proof.
  intros P M H A D I. set (e:=map (shift p) (evenpart p m a)).
  assert (J:incl e d).
  { intros x X. apply I. apply in_map_iff in X as [v [<- V]]. apply in_map.
    apply filter_In in V as [U W]. apply andb_true_iff in W. apply filter_In. tauto. }
  assert (N:NoDup e).
  { apply distinct_map;[apply NoDup_filter;exact (proj1 A)|]. intros;now apply (shift_inj p). }
  assert (F:forall x,In x e->both m2 m2 x=true).
  { intros x X. apply in_map_iff in X as [u [<- U]]. apply filter_In in U as [_ T].
    apply andb_true_iff in T as [_ Y]. unfold both,shift. cbn [fst snd]. now rewrite factor_two,Y. }
  pose proof (enough_points _ _ _ N J F) as R. unfold e in R. rewrite length_map in R.
  pose proof (band_size p m _ a P M H A) as C.
  pose proof (even_count k).
  pose proof (balance _ _ m2 m2 D ltac:(lia)). rewrite color_partition. lia.
Qed.

Lemma extra_spent p m b n a d : 0<=b -> legal n a -> incl (carry p m a) d ->
  total (oddpart p m a) (fun x=>credit b (snd x))<=total d (extra b).
Proof.
  intros B A I.
  transitivity (total (map (shift p) (oddpart p m a)) (extra b)).
  - rewrite sum_map. apply sum_le. intros x X. apply filter_In in X as [_ W].
    apply andb_true_iff in W as [_ Y]. unfold oddlevel in Y. apply negb_true_iff in Y.
    unfold extra,mono,shift. cbn [fst snd]. rewrite factor_two,Y. reflexivity.
  - apply sub_sum.
    + apply distinct_map;[apply NoDup_filter; exact (proj1 A)|]. intros;now apply (shift_inj p).
    + intros x X. apply I. apply in_map_iff in X as [u [<- U]]. apply in_map.
      apply filter_In in U as [G H]. apply andb_true_iff in H. apply filter_In. tauto.
    + intro x. now apply extra_pos.
Qed.

(* Charge the dots on the odd rows. For y<=n charge the first completion.
   For y>n charge just the original seed. The only exception is a seed dot
   in a cropped column. Each such column needs at most two exceptions. *)
Definition row_cost b i := 152*b*bit (oddlevel i)-odd_weight b i.
Definition low n b i := if i<=?z n then row_cost b i else 0.
Definition high n b i := if i<=?z n then 0 else row_cost b i.
Lemma row_cost_bounds b i : 0<=b -> 0<=row_cost b i<=152*b.
Proof.
  intro B. pose proof (credit_bounds b i B).
  unfold row_cost,odd_weight,bit. destruct (oddlevel i);lia.
Qed.
Lemma charge_split b n n' a s : 0<=b -> (n<=n')%nat -> legal n a -> legal n' s ->
    total a (fun x=>row_cost b (snd x))+total s (fun x=>high n b (snd x))<=
      2*total (levels n') (row_cost b).
Proof.
  intros B H A S.
  pose proof (weighted_family _ _ _ (low n b) (levels n') (larger_square _ _ _ H A) fixed_row
    ltac:(intro i;unfold low;destruct (i<=?z n);[apply row_cost_bounds;lia|lia])
    ltac:(intros x I;apply level_ok;unfold inside in I;lia)) as W.
  pose proof (weighted_family _ _ _ (high n b) (levels n') S fixed_row
    ltac:(intro i;unfold high;destruct (i<=?z n);[lia|apply row_cost_bounds;lia])
    ltac:(intros x I;apply level_ok;unfold inside in I;lia)) as R.
  assert (F:total a (fun x=>low n b (snd x))=total a (fun x=>row_cost b (snd x))).
  { apply sum_ext. intros x X. pose proof (proj1 (proj2 A) x X) as L.
    unfold inside in L. unfold low. rewrite (proj2 (Z.leb_le _ _) (proj2 (proj2 L))). reflexivity. }
  assert (T:total (levels n') (low n b)+total (levels n') (high n b)=total (levels n') (row_cost b)).
  { rewrite <-sum_add. apply sum_ext. intros i _. unfold low,high. destruct (i<=?z n);lia. }
  cbv beta in W,R. rewrite F in W. unfold point in *. lia.
Qed.
Lemma paid_odd s b : (forall x,In x s->oddlevel (snd x)=true) ->
   total s (fun x:point=>row_cost b (snd x))=
     152*b*z (length s)-total s (fun x=>credit b (snd x)).
Proof.
  intros H. rewrite <-sum_const,<-sum_sub. apply sum_ext. intros x X.
  unfold row_cost,odd_weight. rewrite (H x X). cbn [bit]. lia.
Qed.
Lemma crop_cost p t b n n' : goodprime p -> 0<=b -> (n<=n')%nat -> 4*p<=z n' ->
  total (seed p t) (fun x=>row_cost b (snd x)) <=
  total (clipped p t n) (fun x=>row_cost b (snd x))+
    total (seed p t) (fun x=>high n b (snd x))+304*b*(z n'-z n).
Proof.
  intros P B W U. pose proof (proj2 P) as G.
  pose proof (larger_square (size p) n' _ ltac:(unfold size;lia) (proj1 (seed_ok p t P))) as S.
  pose proof (extra_lines _ _ _ fst W S fixed_column ltac:(intros;unfold inside in *;lia)) as T.
  unfold clipped. rewrite filter_weight.
  transitivity (total (seed p t) (fun x=>bit (fits_grid n x)*row_cost b (snd x)+
     high n b (snd x)+152*b*bit (z n<?fst x))).
  - apply sum_le. intros x _. unfold fits_grid,high,bit.
    pose proof (row_cost_bounds b (snd x) B).
    destruct (fst x<=?z n) eqn:X;destruct (snd x<=?z n); destruct (z n<?fst x) eqn:Y;
      first [apply Z.leb_le in X |apply Z.leb_gt in X];
      first [apply Z.ltb_lt in Y |apply Z.ltb_ge in Y];cbn [andb];lia.
  - rewrite !sum_add,sum_mul,pop_sum. unfold point in *. nia.
Qed.
Lemma odd_budget p t b m n a : goodprime p -> 0<=b -> m<=2*p ->
  legal n a -> incl (clipped p t n) a ->
  total (clipped p t n) (fun x=>row_cost b (snd x))+
  total (oddpart p m a) (fun x=>row_cost b (snd x))<=total a (fun x=>row_cost b (snd x)).
Proof.
  intros P B M A I. rewrite <-sum_app. apply sub_sum.
  - apply NoDup_app.
    + exact (proj1 (clip_ok _ _ _ P)).
    + apply NoDup_filter. exact (proj1 A).
    + intros x X Y. apply filter_In in X as [X _]. apply filter_In in Y as [_ H].
      pose proof (proj2 (seed_ok p t P) x X) as S. unfold other,band in H.
      rewrite !andb_true_iff,Z.ltb_lt,Z.leb_le in H. lia.
  - intros x X. apply in_app_iff in X as [X|X];[now apply I|now apply filter_In in X as [X _]].
  - intro x. now apply row_cost_bounds.
Qed.
Lemma row_total p b k : goodprime p -> 0<=b -> 4*p<=z (2*k) ->
   total (levels (2*k)) (row_cost b)<=152*b*z k-allowance p b.
Proof.
  intros P B U. pose proof (proj2 P).
  assert (D:NoDup (levels (size p))) by (apply distinct_map;[apply seq_NoDup|intros;lia]).
  assert (I:incl (levels (size p)) (levels (2*k))).
  { intros x X. apply level_ok in X. apply level_ok. unfold size in *. lia. }
  pose proof (sub_sum _ _ (odd_weight b) D I
    ltac:(intro y;pose proof (credit_bounds b y B);unfold odd_weight,bit;destruct (oddlevel y);lia)) as W.
  unfold row_cost,allowance. rewrite sum_sub,sum_mul.
  assert (T:total (levels (2*k)) (fun i=>bit (oddlevel i))=z k).
  { transitivity (total (levels (2*k)) (fun i=>1-bit (m2 i))).
    - apply sum_ext. intros i _. unfold oddlevel,bit. destruct (m2 i);reflexivity.
    - rewrite sum_sub,sum_const,levels_len,even_count. lia. }
  rewrite T. lia.
Qed.

Theorem row_account p t b m n k a : goodprime p -> 0<=b -> m<=2*p ->
  (n<=2*k)%nat -> 4*p<=z (2*k) -> legal n a -> incl (clipped p t n) a ->
  score p b t + 152*b*z (length (oddpart p m a)) <=
     152*b*z (2*k)+304*b*(z (2*k)-z n)+total (oddpart p m a) (fun x=>credit b (snd x)).
Proof.
  intros P B M N U A I. pose proof (proj2 P).
  pose proof (odd_budget p t b m n a P B M A I) as R.
  pose proof (crop_cost p t b n (2*k) P B N U) as C.
  pose proof (row_total p b k P B U) as W.
  pose proof (larger_square (size p) (2*k) _ ltac:(unfold size;lia) (proj1 (seed_ok p t P))) as S.
  pose proof (charge_split _ _ _ _ _ B N A S) as D.
  rewrite (paid_odd (seed p t)) in C.
  2: { intros x X. unfold oddlevel,m2. rewrite negb_true_iff,Z.eqb_neq.
       exact (proj2 (proj2 (seed_ok p t P) x X)). }
  rewrite (paid_odd (oddpart p m a)) in R.
  2: { intros x X. apply filter_In in X as [_ Y]. now apply andb_true_iff in Y as [_ Y]. }
  unfold score. unfold point in *. nia.
Qed.

(* k is half the target side. j is half the larger of 4p and 2k.
   m is half the smaller side. v is the width beyond 4p, or zero. *)
Theorem all_middle p t k j m v b a d : goodprime p ->
  (k<=j)%nat -> 4*p<=z (2*j) -> z (2*j)<=28*z b ->
  0<=m<=2*p -> p+m<=z (2*k) -> 2*m=z (2*k)-v ->
  legal (2*k) a -> legal (2*k) d ->
  incl (clipped p t (2*k)) a -> incl (carry p m a) d ->
  76*z b*(2*z (length a)+z (length d))+score p (z b) t
     <=76*z b*(6*z (2*j)+2*v)+3360*z b*z b.
Proof.
  intros P H U W M V Q A D I J. pose proof (proj2 P) as G.
  pose proof (into_color p m k a d ltac:(lia) ltac:(lia) V A D J) as C.
  pose proof (extra_spent p m (z b) _ a d ltac:(lia) A J) as E.
  pose proof (row_account p t (z b) m (2*k) j a P ltac:(lia) ltac:(lia) ltac:(lia) U A I) as R.
  pose proof (weighted_checker b d ltac:(lia)
     (larger_square (2*k) (28*b) d ltac:(lia) D)) as T.
  pose proof (Z.mul_le_mono_nonneg_l _ _ (76*z b) ltac:(lia) C).
  assert (X:76*z b*(6*z (2*k)-4*m)+152*z b*z (2*j)+304*z b*(z (2*j)-z (2*k)) =
     76*z b*(6*z (2*j)+2*v)) by nia.
  unfold point in *. nia.
Qed.

Theorem even_band p k : goodprime p -> p<=z k ->
  exists s,complete (2*k) s /\
  19*z (length s)<=37*Z.max (z (2*k)) (4*p)+24*(Z.max (z (2*k)) (4*p)-4*p)+312.
Proof.
  intros P G. pose proof (proj2 P) as GP. set (j:=Nat.max k (Z.to_nat (2*p))).
  set (v:=z (2*j)-4*p). set (m:=Z.min (z k) (2*p)).
  assert (H:z (2*j)=Z.max (z (2*k)) (4*p) /\ (k<=j)%nat /\
      0<=v /\ 0<=m<=2*p /\ p+m<=z (2*k) /\ 2*m=z (2*k)-v) by
     (unfold m,v,j;lia).
  set (b:=Z.to_nat ((z (2*j)+27)/28)).
  assert (W:z (2*j)<=28*z b<=z (2*j)+26).
  { unfold b. pose proof (Z.div_mod (z (2*j)+27) 28 ltac:(lia)).
    pose proof (Z.mod_pos_bound (z (2*j)+27) 28 ltac:(lia)). lia. }
  assert (V:z (2*j)=4*p+v) by (unfold v;lia).
  destruct (far_level p (z b) v P ltac:(lia) ltac:(lia)) as [t [U L]].
  destruct (extend _ _ (clip_ok p t (2*k) P)) as [a [A I]].
  destruct (extend _ _ (carry_ok p m (2*k) a ltac:(lia) (proj1 A))) as [d [D J]].
  pose proof (all_middle p t k j m v b a d P ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) ltac:(lia) (proj1 A) (proj1 D) I J) as T.
  assert (Q:76*(2*z (length a)+z (length d))<=444*z (2*j)+288*v+3735).
  { apply Z.mul_le_mono_pos_l with (p:=z b);[lia|].
    assert (R:28*z b*z b<=(z (2*j)+26)*z b) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (E:z b*z (2*j)=z b*(4*p+v)) by (rewrite V;reflexivity).
    nia. }
  destruct (Z_le_dec (z (length a)) (z (length d)));
   [exists a|exists d];split;try assumption;lia.
Qed.
Theorem uniform_bound p n : goodprime p -> 2*p<=z n ->
  exists s, complete n s /\
    19*z (length s)<=37*Z.max (z n) (4*p)+24*(Z.max (z n) (4*p)-4*p)+400.
Proof.
  intros P H. set (k:=Z.to_nat (z n/2)).
  assert (K:p<=z k /\ z (2*k)<=z n<=z (2*k)+1).
  { unfold k. pose proof (Z.div_mod (z n) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (z n) 2 ltac:(lia)). lia. }
  destruct (even_band p k P ltac:(lia)) as [a [A F]].
  destruct (pad (2*k) n a ltac:(lia) A) as [s [S U]].
  exists s. split;[assumption|]. lia.
Qed.
Print Assumptions all_middle.
Print Assumptions even_band.
Print Assumptions uniform_bound.
