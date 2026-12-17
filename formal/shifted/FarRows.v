(* Weighted accounting for the deleted corners. Physical rows lie in the
   unpadded square. The checkerboard weights use the larger square. *)
From Coq Require Import ZArith Znumtheory Lia List Bool.
Require Import LargeGrid Finite Charges Packing Lift Modular Average Checker Transfer.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Lemma sub_sum {T} (xs ys:list T) f :
  NoDup xs -> incl xs ys -> (forall x,0<=f x) -> total xs f <= total ys f.
Proof.
  intros D. revert ys. induction D as [|a l N D IH];intros ys I P.
  - apply sum_pos. auto.
  - destruct (in_split _ _ (I a (or_introl eq_refl))) as [u [v H]]. subst ys.
    assert (S:incl l (u++v)).
    { intros x X. specialize (I x (or_intror X)). apply in_app_iff in I.
      apply in_app_iff. destruct I as [H|[H|H]]; [auto|subst;contradiction|auto]. }
    specialize (IH _ S P). rewrite sum_app in IH. rewrite sum_app.
    cbn [total]. lia.
Qed.
Lemma filter_weight {T} (xs:list T) (g:T->bool) f :
    total (filter g xs) f = total xs (fun a=>bit (g a)*f a).
Proof.
  induction xs as [|u l IH];[reflexivity|]. cbn [filter total].
  destruct (g u);cbn [total bit];lia.
Qed.

Definition odd_weight b y := bit (oddlevel y)*credit b y.
Definition allowance p b := total (levels (size p)) (odd_weight b).
Definition tile_weight p b a := credit b (snd (site p a)).
Definition score p b t :=
  152*b*z (length (seed p t)) + 2*allowance p b -
    total (seed p t) (fun a=>credit b (snd a)).
Definition physical p (w j:Z) := p+2*((lift p w+3*p*j)/3).

Lemma physical_facts p w j : goodprime p -> unit p w -> 0<=j<=1 ->
    1<=physical p w j<=4*p /\ oddlevel (physical p w j)=true /\
    3*(physical p w j-p)=2*(lift p w+3*p*j).
Proof.
  intros P W J. destruct (label_info _ _ P W) as [_ [[r R] [B _]]].
  destruct (prime_facts _ P). pose proof (proj2 P).
  assert (E:(lift p w+3*p*j)/3=r+p*j).
  { replace (lift p w+3*p*j) with ((r+p*j)*3) by (rewrite R;ring).
    now rewrite Z.div_mul by lia. }
  unfold physical. rewrite E. unfold oddlevel,m2. rewrite negb_true_iff,Z.eqb_neq.
  rem_facts p 2. rem_facts (p+2*(r+p*j)) 2. repeat split;nia.
Qed.
Lemma physical_inj p w j v k : goodprime p -> unit p w -> unit p v ->
  0<=j<=1 -> 0<=k<=1 -> physical p w j=physical p v k -> w=v /\ j=k.
Proof.
  intros P W V J K H.
  destruct (physical_facts _ _ _ P W J) as [_ [_ A]].
  destruct (physical_facts _ _ _ P V K) as [_ [_ B]].
  assert (D:(p|w-v)).
  { exists (label p v-label p w+3*(k-j)). unfold lift in A,B. nia. }
  pose proof (same_residue _ _ _ W V D). subst v. pose proof (proj2 P).
  split;[reflexivity|]. nia.
Qed.
Definition potential p b w :=
    credit b (physical p w 0)+credit b (physical p w 1).
Lemma all_rows p b : goodprime p -> 0<=b ->
    total (units p) (potential p b)<=allowance p b.
Proof.
  intros P B. pose proof (proj2 P) as G.
  set (rows:=list_prod (units p) [0;1]).
  set (f:=fun x:point=>physical p (fst x) (snd x)).
  assert (fact:forall x,In x rows->unit p (fst x) /\ 0<=snd x<=1).
  { intros [w j] X. apply in_prod_iff in X as [U J]. cbn [fst snd].
    apply (units_ok _ _ P) in U. cbn in J. intuition lia. }
  assert (D:NoDup (map f rows)).
  { apply distinct_map.
    - apply distinct_prod;[apply units_distinct|]. repeat constructor;cbn;intuition congruence.
    - intros [w j] [v k] C E H. pose proof (fact (w,j) C) as [U J].
      pose proof (fact (v,k) E) as [V K].
      destruct (physical_inj p w j v k P U V J K H). congruence. }
  assert (I:incl (map f rows) (levels (size p))).
  { intros y Y. apply in_map_iff in Y as [x [<- X]]. apply level_ok.
    destruct (fact x X) as [U J]. unfold f,size. rewrite Z2Nat.id by lia.
    exact (proj1 (physical_facts _ _ _ P U J)). }
  transitivity (total (map f rows) (odd_weight b)).
  - rewrite sum_map. unfold rows, point. rewrite sum_prod. apply sum_le.
    intros w W. apply (units_ok _ _ P) in W.
    cbn [total]. unfold potential,odd_weight,f. cbn [fst snd].
    rewrite (proj1 (proj2 (physical_facts p w 0 P W ltac:(lia)))),
       (proj1 (proj2 (physical_facts p w 1 P W ltac:(lia)))). unfold bit. lia.
  - apply sub_sum;[assumption|assumption|].
    intros y. unfold odd_weight,bit. pose proof (credit_bounds b y B).
    destruct (oddlevel y);lia.
Qed.
Lemma all_tiles p b : goodprime p -> 0<=b ->
    total (tiles p) (tile_weight p b)<=2*(p-1)*allowance p b.
Proof.
  intros P B. unfold tiles,tile,point. rewrite !sum_prod.
  transitivity (total (units p) (fun _=>2*total (units p) (potential p b))).
  - apply sum_le. intros u _. rewrite <-sum_mul. apply sum_le.
    intros w _. unfold potential,physical,tile_weight,site,Y,iy,mate,corners.
    cbn [total fst snd]. lia.
  - rewrite sum_const,units_count by assumption. pose proof (all_rows _ _ P B).
    pose proof (proj2 P). nia.
Qed.

(* Among the ordinary labels the two residues for r are 3r and p-3r.
   For each choice of u, the deleted sites are on the two farther rows. *)
Definition ordinary p q := map (fun r=>3*r) (levels q) ++ map (fun r=>p-3*r) (levels q).
Definition division p q := 3*z q<p<3*z q+3.
Lemma label_r p q r : goodprime p -> division p q -> In r (levels q) ->
    label p (3*r)=0 /\ label p (p-3*r)= -1.
Proof.
  intros P Q R. apply level_ok in R. unfold division in Q.
  assert (H:unit p (3*r)) by (unfold unit;lia).
  rewrite label_flip by assumption.
  assert (L:label p (3*r)=0).
  { unfold label. replace (3*r) with (r*3) by ring. rewrite Z.mod_mul by lia. reflexivity. }
  rewrite L. auto.
Qed.
Lemma ordinary_ok p q w : goodprime p -> division p q -> In w (ordinary p q) ->
   unit p w /\ (label p w=0 \/ label p w= -1).
Proof.
  intros P Q W. apply in_app_iff in W. destruct W as [W|W];
    apply in_map_iff in W as [r [<- R]];pose proof (label_r p q r P Q R) as [U V];
    apply level_ok in R;unfold unit,division in *;tauto || intuition lia.
Qed.
Lemma ordinary_unique p q : goodprime p -> NoDup (ordinary p q).
Proof.
  intros P. assert (D:NoDup (levels q)).
  { apply distinct_map;[apply seq_NoDup|intros;lia]. }
  apply NoDup_app;[apply distinct_map;[assumption|intros;lia]|apply distinct_map;[assumption|intros;lia]|].
  intros x A B. apply in_map_iff in A as [r [<- _]]. apply in_map_iff in B as [t [E _]].
  apply (proj2 (prime_facts _ P)). replace p with ((r+t)*3) by lia. apply Z.mod_mul. lia.
Qed.
Lemma ordinary_count p q : z (length (ordinary p q))=2*z q.
Proof. unfold ordinary. rewrite length_app,!length_map,levels_len. lia. Qed.

Definition delete p (x:point) : tile := (x,corner (label p (fst x)) (label p (snd x))).
Definition kept p (a:tile) := keep (label p (row a)) (label p (mate a)) (snd a).
Definition missing p := filter (fun a=>negb (kept p a)) (tiles p).
Definition charges p b w := credit b (physical p w (if label p w =? 0 then 1 else 0)).

Lemma ordinary_cuts p q b : goodprime p -> division p q -> 0<=b ->
  2*z q * total (ordinary p q) (charges p b) <= total (missing p) (tile_weight p b).
Proof.
  intros P Q B. set (rs:=ordinary p q). set (cuts:=map (delete p) (list_prod rs rs)).
  assert (C:NoDup cuts).
  { apply distinct_map.
    - apply distinct_prod;now apply ordinary_unique.
    - unfold delete. intros. congruence. }
  assert (I:incl cuts (missing p)).
  { intros a A. apply in_map_iff in A as [[u w] [<- R]]. apply in_prod_iff in R as [U W].
    destruct (ordinary_ok _ _ _ P Q U) as [E F].
    destruct (ordinary_ok _ _ _ P Q W) as [G H].
    apply filter_In. split.
    - apply in_prod_iff. split.
      + apply in_prod_iff. split;now apply (units_ok _ _ P).
      + unfold delete. cbn [fst snd]. destruct F as [F|F];destruct H as [H|H];
          rewrite F,H;cbn;tauto.
    - unfold kept,delete,row,mate. cbn [fst snd]. destruct F as [F|F];destruct H as [H|H];
          rewrite F,H;reflexivity. }
  transitivity (total cuts (tile_weight p b)).
  - unfold cuts. rewrite sum_map. unfold point. rewrite sum_prod.
    transitivity (total rs (fun _=>total rs (charges p b))).
    + unfold rs. rewrite sum_const,ordinary_count. nia.
    + apply sum_le. intros u U. apply sum_le. intros w W.
      destruct (ordinary_ok _ _ _ P Q U) as [_ F].
      unfold tile_weight,site,Y,iy,mate,delete,charges,physical. cbn [fst snd].
      destruct F as [F|F];rewrite F;reflexivity.
  - apply sub_sum;[assumption|assumption|intros;apply credit_bounds;assumption].
Qed.
Lemma charge_pair p q b r : goodprime p -> division p q -> p<=7*b -> In r (levels q) ->
   6*p-36*b+12*r <= charges p b (3*r)+charges p b (p-3*r).
Proof.
  intros P Q B R. pose proof (label_r _ _ _ P Q R) as [U V].
  apply level_ok in R. unfold division in Q.
  assert (A:=credit_lower b (3*p+2*r) ltac:(lia) ltac:(lia)).
  assert (D:=credit_lower b (p-2*r) ltac:(lia) ltac:(lia)).
  unfold charges,physical,lift. rewrite U,V.
  change (0=?0) with true. change (-1=?0) with false. cbn beta iota.
  replace (3*r+p*0+3*p*1) with ((r+p)*3) by ring.
  replace (p-3*r+p*(-1)+3*p*0) with ((-r)*3) by ring.
  rewrite !Z.div_mul by lia.
  replace (p+2*(r+p)) with (3*p+2*r) by ring. replace (p+2*(-r)) with (p-2*r) by ring.
  lia.
Qed.
Lemma charge_total p q b : goodprime p -> division p q -> p<=7*b ->
  2*z q*(3*p+3*(z q+1)-18*b)<=total (ordinary p q) (charges p b).
Proof.
  intros P Q B. unfold ordinary. rewrite sum_app,!sum_map,<-sum_add.
  transitivity (total (levels q) (fun r=>6*p-36*b+12*r)).
  - rewrite sum_add,sum_const,levels_len,sum_mul. pose proof (triangular q). nia.
  - apply sum_le. intros r R. now apply (charge_pair _ _ _ _ P Q B R).
Qed.

Lemma partition_tiles p b :
    total (pool p) (tile_weight p b)+total (missing p) (tile_weight p b) =
    total (tiles p) (tile_weight p b).
Proof.
  unfold missing,pool. rewrite !filter_weight,<-sum_add. apply sum_ext. intros a _.
  unfold kept. destruct (keep (label p (row a)) (label p (mate a)) (snd a));cbn [bit negb];lia.
Qed.
Lemma average_credit p b : goodprime p ->
  total (units p) (fun t=>total (seed p t) (fun a=>credit b (snd a))) =
  total (pool p) (tile_weight p b).
Proof.
  intros P. transitivity (total (units p) (fun t=>total (pool p)
      (fun a=>bit ((row a*mate a) mod p =? t)*tile_weight p b a))).
  - apply sum_ext. intros t _. unfold seed,group. now rewrite sum_map,filter_weight.
  - rewrite sum_swap. apply sum_ext. intros a H.
    transitivity (total (units p) (fun t=>tile_weight p b a * bit ((row a*mate a) mod p =? t))).
    + apply sum_ext. intros. ring.
    + rewrite sum_mul,sum_one;[ring|apply units_distinct|].
      destruct (pool_valid _ _ P H) as [U [W _]].
      apply (units_ok _ _ P). now apply product_unit.
Qed.
(* If the grid is wider than 4p, v is the extra width. The padded side
   28b is at most 4p+v+26 because the board under consideration is even. *)
Lemma cut_gain p q b v : goodprime p -> division p q -> 0<=v ->
   4*p<=28*b<=4*p+v+26 ->
   40*b*(p-1)*(p-1)-(780+28*v)*b*(p-1)<=9*total (missing p) (tile_weight p b).
Proof.
  intros P Q V B. pose proof (proj2 P) as G.
  pose proof (ordinary_cuts p q b P Q ltac:(lia)) as T.
  pose proof (charge_total p q b P Q ltac:(lia)) as W.
  unfold division in Q.
  assert (H: 9*(2*z q)*(2*z q)*(10*b-25-v)<=9*total (missing p) (tile_weight p b)).
  { assert (H:2*z q*(10*b-25-v)<=total (ordinary p q) (charges p b)) by nia.
    nia. }
  assert (K:4*(p-1)*(p-1)-8*(p-1)<=9*(2*z q)*(2*z q)<=4*(p-1)*(p-1)) by nia.
  assert (L: (4*(p-1)*(p-1)-8*(p-1))*(10*b)<=9*(2*z q)*(2*z q)*(10*b))
      by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (D: 9*(2*z q)*(2*z q)*(25+v)<=28*b*(p-1)*(25+v))
      by (apply Z.mul_le_mono_nonneg_r;nia).
  nia.
Qed.
Theorem far_level p b v : goodprime p -> 0<=v -> 4*p<=28*b<=4*p+v+26 ->
   exists t,unit p t /\ (528*(p-1)-87-4*v)*b<=score p b t.
Proof.
  intros P V B. pose proof (proj2 P) as G. set (q:=Z.to_nat (p/3)).
  assert (Q:division p q).
  { unfold division,q. pose proof (proj2 (prime_facts _ P)). rem_facts p 3. lia. }
  assert (N:units p<>[]).
  { pose proof (units_count _ P). intro U. rewrite U in H. cbn in H. lia. }
  destruct (some_large (units p) (score p b) (9*((528*(p-1)-87-4*v)*b)) N) as [t [I L]].
  - unfold score. rewrite sum_sub,sum_add,sum_mul,sum_const,average_credit,levels_total,units_count
        by assumption.
    pose proof (pool_count p P) as C. pose proof (partition_tiles p b).
    pose proof (all_tiles p b P ltac:(lia)).
    pose proof (cut_gain p q b v P Q V B).
    pose proof (Z.mul_le_mono_nonneg_l _ _ (152*b) ltac:(lia) C).
    assert (F:0<=v*b*(p-1)) by (apply Z.mul_nonneg_nonneg;nia). nia.
  - exists t. split;[now apply (units_ok _ _ P)|lia].
Qed.
Print Assumptions far_level.
