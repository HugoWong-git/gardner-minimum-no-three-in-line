(* Average the explicitly retained corners over the nonzero levels. *)
From Coq Require Import ZArith Znumtheory Lia List Bool.
Require Import LargeGrid Finite Charges Lift Modular Collisions.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Lemma distinct_map {A B} (f:A->B) l : NoDup l ->
  (forall a b, In a l -> In b l -> f a=f b -> a=b) -> NoDup (map f l).
Proof.
  induction 1 as [|a s N D IH];intro F; cbn [map];constructor.
  - intro H. apply in_map_iff in H as [b [E I]].
    specialize (F b a (or_intror I) (or_introl eq_refl) E). subst. contradiction.
  - apply IH. intros x y U V. apply F; now right.
Qed.
Lemma distinct_prod {A B} (l:list A) (r:list B) :
   NoDup l -> NoDup r -> NoDup (list_prod l r).
Proof.
  intros D R. induction D as [|a l H D IH];[constructor|].
  cbn [list_prod]. apply NoDup_app;[apply distinct_map;[assumption|congruence]|assumption|].
  intros [x y] E F. apply in_map_iff in E as [b [G _]]. apply in_prod_iff in F.
  injection G. intros. subst. tauto.
Qed.
Lemma sum_prod {A B} (l:list A) (r:list B) f :
  total (list_prod l r) f = total l (fun i=>total r (fun j=>f (i,j))).
Proof.
  induction l;cbn [list_prod total];[reflexivity|]. rewrite sum_app,sum_map,IHl. reflexivity.
Qed.
Lemma sum_filter {A} (l:list A) f :
  z (length (filter f l))=total l (fun a=>bit (f a)).
Proof.
  induction l as [|a l H];cbn [filter length total];[reflexivity|].
  unfold bit at 1. destruct (f a);cbn [length];lia.
Qed.
Lemma sum_one l x : NoDup l -> In x l -> total l (fun y=>bit (x=?y))=1.
Proof.
  induction 1 as [|a l N D IH];intros I;[contradiction|]. cbn [total].
  destruct (x=?a) eqn:E.
  - apply Z.eqb_eq in E. subst.
    assert (F:total l (fun y=>bit (a=?y))=total l (fun _=>0)).
    { apply sum_ext. intros i H. destruct (a=?i) eqn:U;[|reflexivity].
      apply Z.eqb_eq in U. subst. contradiction. }
    rewrite F,sum_const. unfold bit. lia.
  - apply Z.eqb_neq in E. destruct I as [I|I];[congruence|].
    rewrite IH by assumption. reflexivity.
Qed.
Lemma some_large {A} (l:list A) f m : l<>[] -> m*z (length l)<=9*total l f ->
  exists t, In t l /\ m<=9*f t.
Proof.
  assert (T: (exists t, In t l /\ m<=9*f t) \/ (forall t, In t l -> 9*f t<m)).
  { induction l as [|a l IH]; [right;intros t H;contradiction|].
    destruct (Z_le_dec m (9*f a));[left;exists a;split;[now left|assumption]|].
    destruct IH as [[t [I L]]|F].
    - left. exists t. split;[now right|assumption].
    - right. intros t [<-|I];[lia|auto]. }
  intros N H. destruct T as [T|T];[assumption|].
  pose proof (sum_le l (fun t=>9*f t) (fun _=>m-1) ltac:(intros t I;change (9*f t<=m-1);specialize (T t I);lia)) as E.
  rewrite sum_mul,sum_const in E. assert (0<z (length l)) by (destruct l;[contradiction|cbn [length];lia]). nia.
Qed.

Definition units p := levels (Z.to_nat (p-1)).
Lemma units_ok p u : goodprime p -> (In u (units p) <-> unit p u).
Proof.
  intros [_ G]. unfold units,unit. rewrite level_ok,Z2Nat.id by lia. lia.
Qed.
Lemma units_count p : goodprime p -> z (length (units p))=p-1.
Proof. intros [_ G]. unfold units. rewrite levels_len. apply Z2Nat.id. lia. Qed.
Lemma units_distinct p : NoDup (units p).
Proof. apply distinct_map;[apply seq_NoDup|intros;lia]. Qed.

Definition corners : list point := [(0,0);(0,1);(1,0);(1,1)].
Definition tiles p := list_prod (list_prod (units p) (units p)) corners.
Definition pool p := filter (fun a=>keep (label p (row a)) (label p (mate a)) (snd a)) (tiles p).
Definition group p t := filter (fun a=>((row a*mate a) mod p =? t)) (pool p).
Definition seed p t := map (site p) (group p t).
Lemma pool_valid p s : goodprime p -> In s (pool p) -> valid p ((row s*mate s) mod p) s.
Proof.
  intros P E. destruct s as [[u w] [i j]]. unfold pool,tiles in E.
  apply filter_In in E as [R K]. apply in_prod_iff in R as [T Q].
  apply in_prod_iff in T as [U W]. apply (units_ok _ _ P) in U,W. unfold valid. cbn [row mate ix iy fst snd].
  assert (0<=i<=1 /\ 0<=j<=1).
  { unfold corners in Q. cbn in Q. destruct Q as [Q|[Q|[Q|[Q|Q]]]];[injection Q|injection Q|injection Q|injection Q|contradiction];intros;lia. }
  tauto.
Qed.
Lemma group_valid p t a : goodprime p -> In a (group p t) -> valid p t a.
Proof.
  intros P E. unfold group in E. apply filter_In in E as [I H].
  apply Z.eqb_eq in H. subst. now apply pool_valid.
Qed.
Lemma seed_ok p t : goodprime p -> legal (Z.to_nat (4*p)) (seed p t) /\
   (forall a,In a (seed p t) -> (fst a<=p \/ 3*p<fst a) /\ snd a mod 2<>0).
Proof.
  intros P. assert (V:=fun s=>group_valid p t s P).
  split;[split|].
  - apply distinct_map.
    + apply NoDup_filter,NoDup_filter,distinct_prod.
      * apply distinct_prod; apply units_distinct.
      * unfold corners. repeat constructor;cbn;intuition congruence.
    + intros a b A B. now apply (site_inj p t a b P (V a A) (V b B)).
  - split.
    + intros a A. apply in_map_iff in A as [x [<- X]]. exact (proj1 (strips _ _ _ P (V _ X))).
    + intros a b c A B C. apply in_map_iff in A as [x [<- X]].
      apply in_map_iff in B as [y [<- Y]]. apply in_map_iff in C as [z' [<- Z]].
      intros L H R. apply (no_triples _ _ _ _ _ P (V _ X) (V _ Y) (V _ Z));congruence.
  - intros a A. apply in_map_iff in A as [x [<- X]]. exact (proj2 (strips _ _ _ P (V _ X))).
Qed.
Lemma levels_total p : goodprime p ->
   total (units p) (fun t=>z (length (seed p t))) = z (length (pool p)).
Proof.
  intros P. unfold seed,group.
  transitivity (total (units p) (fun t=>total (pool p)
      (fun a=>bit ((row a*mate a) mod p =? t)))).
  - apply sum_ext. intros t _. now rewrite length_map,sum_filter.
  - rewrite sum_swap. transitivity (total (pool p) (fun _=>1)).
    + apply sum_ext. intros a H. apply sum_one;[apply units_distinct|].
      destruct (pool_valid _ _ P H) as [U [W _]].
      apply (units_ok _ _ P). now apply product_unit.
    + rewrite sum_const. lia.
Qed.

Definition exceptional p u := bit ((p+u) mod 3 =? 0).
Lemma cost p u : goodprime p -> unit p u ->
   bit (special (label p u)) = exceptional p u.
Proof.
  intros P U. destruct (label_info _ _ P U) as [_ [_ [_ H]]]. unfold exceptional.
  rewrite <- Z.eqb_eq in H. apply Bool.eq_true_iff_eq in H. now rewrite H.
Qed.
Lemma retained k l : -2<=k<=1 -> -2<=l<=1 ->
   total corners (fun h=>bit (keep k l h)) =
   3+bit (special k)+bit (special l)-2*bit (special k)*bit (special l).
Proof.
  intros K L. assert (A:k= -2 \/ k= -1 \/ k=0 \/ k=1) by lia.
  assert (B:l= -2 \/ l= -1 \/ l=0 \/ l=1) by lia.
  destruct A as [->|[->|[->| ->]]];destruct B as [->|[->|[->| ->]]];reflexivity.
Qed.
Lemma block p n : total (levels (3*n)) (exceptional p)=z n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  replace (3*S n)%nat with (S (S (S (3*n)))) by lia.
  rewrite !sum_next,IH. unfold exceptional.
  assert (E:forall a, (p+(3*z n+a)) mod 3=(p+a) mod 3).
  { intro a. replace (p+(3*z n+a)) with (p+a+z n*3) by ring. now rewrite Z.mod_add by lia. }
  replace (z (S (S (S (3*n))))) with (3*z n+3) by lia.
  replace (z (S (S (3*n)))) with (3*z n+2) by lia.
  replace (z (S (3*n))) with (3*z n+1) by lia.
  rewrite !E. unfold bit. rem_facts (p+1) 3. rem_facts (p+2) 3. rem_facts (p+3) 3.
  destruct ((p+1) mod 3=?0) eqn:A;destruct ((p+2) mod 3=?0) eqn:B;
    destruct ((p+3) mod 3=?0) eqn:C;
    first [apply Z.eqb_eq in A | apply Z.eqb_neq in A];
    first [apply Z.eqb_eq in B | apply Z.eqb_neq in B];
    first [apply Z.eqb_eq in C | apply Z.eqb_neq in C];lia.
Qed.
Lemma population p : goodprime p ->
   let b:=total (units p) (exceptional p) in
   9*(3*(p-1)*(p-1)+2*(p-1)*b-2*b*b)>=31*(p-1)*(p-1).
Proof.
  intros P. cbn zeta. unfold units. destruct (prime_facts _ P) as [_ F].
  destruct P as [_ G]. rem_facts p 3. set (q:=Z.to_nat (p/3)).
  assert (H:p=3*z q+1 \/ p=3*z q+2) by (unfold q;lia).
  destruct H as [H|H].
  - replace (Z.to_nat (p-1)) with (3*q)%nat by lia. rewrite block. nia.
  - replace (Z.to_nat (p-1)) with (S (3*q)) by lia. rewrite sum_next,block.
    assert (exceptional p (z (S (3*q)))=1).
    { unfold exceptional. replace (p+z (S (3*q))) with ((2*z q+1)*3) by lia.
      rewrite Z.mod_mul by lia. reflexivity. }
    rewrite H0. nia.
Qed.
Lemma pool_count p : goodprime p -> 31*(p-1)*(p-1)<=9*z (length (pool p)).
Proof.
  intros P. unfold pool,tiles,tile,point. rewrite sum_filter,!sum_prod.
  set (b:=total (units p) (exceptional p)).
  assert (E:forall u,In u (units p) ->
    total (units p) (fun w=>total corners (fun h=>bit
      (keep (label p u) (label p w) h))) =
    (3+exceptional p u)*(p-1)+b-2*exceptional p u*b).
  { intros u I. apply (units_ok _ _ P) in I.
    transitivity (total (units p) (fun w=>
      3+exceptional p u+exceptional p w-2*exceptional p u*exceptional p w)).
    - apply sum_ext. intros w W. apply (units_ok _ _ P) in W.
      rewrite (retained _ _ (proj1 (label_info _ _ P I)) (proj1 (label_info _ _ P W))).
      now rewrite !(cost _ _ P) by assumption.
    - rewrite sum_sub,sum_add,sum_const,sum_mul,units_count by assumption. reflexivity. }
  assert (L:total (units p) (fun u=> total (units p) (fun w=>total corners
        (fun h=>bit (keep (label p u) (label p w) h)))) =
     total (units p) (fun u=>3*(p-1)+b+(p-1-2*b)*exceptional p u)).
  { apply sum_ext. intros u U. rewrite (E u U). ring. }
  change (31*(p-1)*(p-1) <= 9*total (units p) (fun u=>total (units p)
      (fun w=>total corners (fun h=>bit (keep (label p u) (label p w) h))))).
  rewrite L,sum_add,sum_const,sum_mul,units_count by assumption.
  pose proof (population _ P). unfold b. cbn zeta in H. nia.
Qed.

Theorem shifted_seed p : goodprime p ->
  exists t, unit p t /\ legal (Z.to_nat (4*p)) (seed p t) /\
  (forall a,In a (seed p t) -> (fst a<=p \/ 3*p<fst a) /\ snd a mod 2<>0) /\
  31*(p-1)<=9*z (length (seed p t)).
Proof.
  intros P.
  assert (N:units p<>[]) by (pose proof (units_count _ P); destruct P;
       intro H';rewrite H' in H;cbn in H;lia).
  destruct (some_large (units p) (fun t=>z (length (seed p t))) (31*(p-1)) N)
    as [t [I L]].
  - rewrite (units_count _ P),(levels_total _ P). now apply pool_count.
  - exists t. apply (units_ok _ _ P) in I. destruct (seed_ok p t P). tauto.
Qed.
Print Assumptions shifted_seed.
