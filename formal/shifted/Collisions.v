(* A shared diagonal forces opposite endpoints of the same modular chord.
   Centering lets one corner deletion deal with both signs simultaneously. *)
From Coq Require Import ZArith Znumtheory Lia List Bool.
Require Import LargeGrid Lift Modular.
Local Open Scope Z_scope.

Lemma chord p t a b : goodprime p -> valid p t a -> valid p t b ->
   X p a+Y p a = X p b+Y p b -> row a<>row b ->
   row a=mate b /\ row b=mate a.
Proof.
  intros P [A [B [C _]]] [D [E [F _]]] S U.
  pose proof (product_level _ _ _ _ _ _ P C F) as [m M].
  set (d:=label p (mate b)+3*ix b+3*iy b-(label p (mate a)+3*ix a+3*iy a)).
  assert (H:row a+mate a-(row b+mate b)=d*p) by (unfold d;unfold X,Y,lift in S;nia).
  assert (K:(p | (row a-row b)*(row b-mate a))).
  { exists (row b*d-m).
    replace ((row a-row b)*(row b-mate a)) with
      (row b*(row a+mate a-(row b+mate b))-(row a*mate a-row b*mate b)) by ring.
    rewrite H,M. ring. }
  destruct (prime_mult _ (proj1 P) _ _ K) as [R|R].
  - exfalso. exact (U (same_residue _ _ _ A D R)).
  - pose proof (same_residue _ _ _ D B R) as L. split;[|assumption].
    apply (same_residue _ _ _ A E). exists d. lia.
Qed.

Lemma phase p u v : goodprime p -> unit p u -> unit p v -> (3|u-v) ->
     label p u=label p v \/
     label p u=1 /\ label p v= -2 \/
     label p u= -2 /\ label p v=1.
Proof.
  intros P U V [h H]. destruct (label_info _ _ P U) as [A [[i I] _]].
  destruct (label_info _ _ P V) as [B [[j J] _]].
  assert (D:(3|p*(label p u-label p v))).
  { exists (i-j-h). unfold lift in I,J. nia. }
  destruct (prime_mult _ prime_3 _ _ D) as [R|[r R]];[|lia].
  apply Z.mod_divide in R;[|lia]. destruct (prime_facts _ P). contradiction.
Qed.

Lemma corner_distinct k i j x y : -2<=k<=1 -> 0<=i<=1 -> 0<=j<=1 ->
   0<=x<=1 -> 0<=y<=1 -> keep k k (i,j)=true -> keep k k (x,y)=true ->
   i+j=x+y -> i=x /\ j=y.
Proof.
  intros K I J X Y A B E.
  assert (Z:k= -2 \/ k= -1 \/ k=0 \/ k=1) by lia.
  unfold keep,same in A,B.
  rewrite Bool.eqb_reflx,andb_true_l,negb_true_iff,andb_false_iff,!Z.eqb_neq in A,B.
  destruct Z as [->|[->|[->| ->]]]; cbn in A,B; lia.
Qed.
Lemma cut_upper i j : 0<=i<=1 -> 0<=j<=1 -> keep 1 (-2) (i,j)=true -> i+j<=1.
Proof.
  intros I J H. unfold keep,same in H. rewrite andb_true_l in H.
  rewrite negb_true_iff,andb_false_iff,!Z.eqb_neq in H. cbn in H. lia.
Qed.
Lemma cut_lower i j : 0<=i<=1 -> 0<=j<=1 -> keep (-2) 1 (i,j)=true -> 1<=i+j.
Proof.
  intros I J H. unfold keep,same in H. rewrite andb_true_l in H.
  rewrite negb_true_iff,andb_false_iff,!Z.eqb_neq in H. cbn in H. lia.
Qed.
Lemma keep_pair p t s : valid p t s ->
    keep (label p (row s)) (label p (mate s)) (ix s,iy s)=true.
Proof. destruct s as [r [i j]]. intros [_ [_ [_ [_ [_ H]]]]]. exact H. Qed.

Lemma no_plus p t a b c : goodprime p -> valid p t a -> valid p t b ->
   valid p t c -> a<>b -> a<>c -> b<>c -> row a=row b ->
   X p a+Y p a=X p b+Y p b -> X p a+Y p a=X p c+Y p c -> False.
Proof.
  intros P A B C AB AC BC R D F. pose proof (proj1 (row_mate _ _ _ _ P A B) R) as S.
  destruct (Z.eq_dec (row a) (row c)) as [E|E].
  - assert (ix a=ix b \/ ix a=ix c \/ ix b=ix c).
    { destruct A as [_ [_ [_ [I _]]]], B as [_ [_ [_ [J _]]]], C as [_ [_ [_ [K _]]]]. lia. }
    unfold X in D,F.
    destruct H as [H|[H|H]].
    + apply AB. apply (tile_eq _ _ _ _ P A B);unfold X;nia.
    + apply AC. apply (tile_eq _ _ _ _ P A C);unfold X;nia.
    + apply BC. apply (tile_eq _ _ _ _ P B C);unfold X;nia.
  - destruct (chord _ _ _ _ P A C F E) as [G J].
    pose proof (keep_pair _ _ _ A) as KA. pose proof (keep_pair _ _ _ B) as KB.
    pose proof (keep_pair _ _ _ C) as KC.
    rewrite <-R,<-S in KB. rewrite G in KA,KB. rewrite J in KC.
    pose proof A as [U [V [_ [I [H _]]]]].
    pose proof B as [_ [_ [_ [L [M _]]]]]. pose proof C as [_ [W [_ [O [Q _]]]]].
    assert (T:(3|mate c-mate a)).
    { destruct (label_info _ _ P V) as [_ [[i A1] _]].
      destruct (label_info _ _ P W) as [_ [[j B1] _]].
      exists (j-i+p*(ix c+iy c-ix a-iy a)). unfold X,Y in F. nia. }
    assert (Z:label p (mate a)+3*(ix a+iy a)=label p (mate c)+3*(ix c+iy c)).
    { destruct P as [_ P]. unfold X,Y,lift in F. nia. }
    assert (Z':ix a+iy a=ix b+iy b) by (destruct P;unfold X,Y in D;rewrite <-R,<-S in D;nia).
    destruct (phase _ _ _ P W V T) as [K|[[K K']|[K K']]].
    + rewrite <-K in KA,KB.
      destruct (corner_distinct _ _ _ _ _ (proj1 (label_info _ _ P W)) I H L M KA KB Z') as [I' J'].
      apply AB. apply (tile_eq _ _ _ _ P A B);unfold X,Y;now rewrite ?R,?S,?I',?J'.
    + rewrite K,K' in KA,KC. pose proof (cut_upper _ _ I H KA).
      pose proof (cut_lower _ _ O Q KC). lia.
    + rewrite K,K' in KA,KC. pose proof (cut_lower _ _ I H KA).
      pose proof (cut_upper _ _ O Q KC). lia.
Qed.

Definition flip p (s:tile) : tile := ((row s,p-mate s),(ix s,1-iy s)).
Lemma reverse_flip p t s : goodprime p -> valid p t s ->
   valid p (p-t) (flip p s).
Proof.
  intros P V. pose proof (keep_pair _ _ _ V) as K.
  destruct V as [A [B [E [I [J H]]]]].
  pose proof (product_unit _ _ _ P A B) as D. rewrite E in D.
  pose proof (proj1 (label_info _ _ P A)) as U.
  pose proof (proj1 (label_info _ _ P B)) as W.
  unfold valid,flip. change (row s) with (fst (fst s)) in *.
  cbn [row mate ix iy fst snd]. rewrite label_flip by assumption.
  split;[assumption|]. split;[unfold unit in *;lia|]. split.
  - symmetry. apply Z.mod_unique with (q:=row s-1-(row s*mate s)/p).
    + unfold unit in *. left;lia.
    + pose proof (Z.div_mod (row s*mate s) p ltac:(unfold unit in B;lia)). unfold row in *. nia.
  - split;[assumption|]. split;[lia|]. now apply keep_flip.
Qed.
Lemma flip_inj p a b : flip p a=flip p b -> a=b.
Proof.
  assert (F:forall s,flip p (flip p s)=s).
  { intros [[u w] [i j]]. unfold flip,row,mate,ix,iy. cbn [fst snd].
    replace (p-(p-w)) with w by ring. replace (1-(1-j)) with j by ring. reflexivity. }
  intro H. now rewrite <- (F a), <-(F b), H.
Qed.
Lemma flip_sum p t a : goodprime p -> valid p t a ->
  X p (flip p a)+Y p (flip p a) = X p a-Y p a+3*p.
Proof.
  intros P [_ [B _]]. unfold X,Y,flip. cbn [row mate ix iy fst snd].
  rewrite lift_flip by assumption. unfold row,mate,ix,iy. ring.
Qed.
Lemma no_minus p t a b c : goodprime p -> valid p t a -> valid p t b ->
   valid p t c -> a<>b -> a<>c -> b<>c -> row a=row b ->
   X p a-Y p a=X p b-Y p b -> X p a-Y p a=X p c-Y p c -> False.
Proof.
  intros P A B C AB AC BC R D F.
  apply (no_plus _ _ _ _ _ P (reverse_flip _ _ _ P A)
           (reverse_flip _ _ _ P B) (reverse_flip _ _ _ P C)).
  - intro H. apply AB. now apply (flip_inj p).
  - intro H. apply AC. now apply (flip_inj p).
  - intro H. apply BC. now apply (flip_inj p).
  - exact R.
  - rewrite (flip_sum _ _ _ P A),(flip_sum _ _ _ P B). lia.
  - rewrite (flip_sum _ _ _ P A),(flip_sum _ _ _ P C). lia.
Qed.

Lemma no_pair p t a b c : goodprime p -> valid p t a -> valid p t b ->
   valid p t c -> a<>b -> a<>c -> b<>c -> row a=row b ->
   det p a b c=0 -> False.
Proof.
  intros P A B C AB AC BC R E. pose proof (proj1 (row_mate _ _ _ _ P A B) R) as S.
  pose proof (proj2 P) as G.
  pose proof A as [_ [_ [_ [I [J _]]]]].
  pose proof B as [_ [_ [_ [K [L _]]]]].
  pose proof C as [_ [_ [_ [M [O _]]]]].
  assert (H : (X p a-X p b)*(Y p a-Y p c)=(X p a-X p c)*(Y p a-Y p b))
     by (clear - E;unfold det in E;nia).
  assert (D : X p a=X p b -> Y p a=Y p b -> False)
     by (intros H1 H2;apply AB;now apply (tile_eq _ _ _ _ P A B)).
  destruct (Z.eq_dec (X p a) (X p b)) as [X0|X0].
  - assert (Y p a<>Y p b) by auto.
    assert (F:X p a=X p c) by (clear - X0 H H0; rewrite X0 in H;nia). pose proof (x_eq _ _ _ _ P A C F) as R'.
    pose proof (proj1 (row_mate _ _ _ _ P A C) R') as S'.
    assert (iy a=iy b \/ iy a=iy c \/ iy b=iy c) by lia.
    destruct H1 as [U|[U|U]].
    + apply H0. unfold Y. now rewrite S,U.
    + apply AC. apply (tile_eq _ _ _ _ P A C F). unfold Y. now rewrite S',U.
    + apply BC. apply (tile_eq _ _ _ _ P B C);[lia|]. unfold Y. now rewrite <-S,S',U.
  - destruct (Z.eq_dec (Y p a) (Y p b)) as [Y0|Y0].
    + assert (F:Y p a=Y p c) by (clear - Y0 X0 H;rewrite Y0 in H;nia). pose proof (y_eq _ _ _ _ P A C F) as R'.
      assert (ix a=ix b \/ ix a=ix c \/ ix b=ix c) by lia.
      destruct H0 as [U|[U|U]].
      * apply X0. unfold X. now rewrite R,U.
      * apply AC. apply (tile_eq _ _ _ _ P A C);[unfold X;now rewrite R',U|lia].
      * apply BC. apply (tile_eq _ _ _ _ P B C);[unfold X;now rewrite <-R,R',U|lia].
    + assert (W : X p a-X p b=Y p a-Y p b \/ X p a-X p b=Y p b-Y p a).
      { clear - X0 Y0 R S I J K L. unfold X,Y in *. rewrite <-R in X0. rewrite <-S in Y0.
        rewrite <-R,<-S. assert (NE:ix a<>ix b) by (intros U;rewrite U in X0;contradiction).
        assert (NF:iy a<>iy b) by (intros U;rewrite U in Y0;contradiction).
        assert (DIFF:ix a-ix b=iy a-iy b \/ ix a-ix b=iy b-iy a) by lia.
        clear - DIFF. destruct DIFF;nia. }
      destruct W as [W|W].
      * apply (no_minus _ _ _ _ _ P A B C AB AC BC R);[lia|clear - H X0 W;rewrite W in H;nia].
      * apply (no_plus _ _ _ _ _ P A B C AB AC BC R);[lia|clear - H X0 W;rewrite W in H;nia].
Qed.

Theorem no_triples p t a b c : goodprime p -> valid p t a -> valid p t b ->
  valid p t c -> a<>b -> a<>c -> b<>c -> area (site p a) (site p b) (site p c)<>0.
Proof.
  intros P A B C AB AC BC E.
  pose proof (det_zero _ _ _ _ _ P A B C E) as D.
  destruct (repeated _ _ _ _ _ P A B C D) as [R|[R|R]].
  - exact (no_pair _ _ _ _ _ P A B C AB AC BC R D).
  - apply (no_pair _ _ _ _ _ P A C B AC AB ltac:(congruence) R). clear - D. unfold det in *. nia.
  - apply (no_pair _ _ _ _ _ P B C A BC ltac:(congruence) ltac:(congruence) R).
    clear - D. unfold det in *. nia.
Qed.
Print Assumptions no_triples.
