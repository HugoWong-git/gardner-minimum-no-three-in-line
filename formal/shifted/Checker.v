(* A small rational four-direction certificate for one checkerboard color.
   No sampling theorem is assumed. On a board of side 28b the bound is
   exactly (30/19) * 28b. *)
From Coq Require Import ZArith Lia List Bool.
Require Import LargeGrid Finite Charges Totals Packing.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Definition bump t k x := pos (Z.abs x-k*t).
Definition axis7 t x :=
   bump t 2 x+bump t 3 x+bump t 4 x+bump t 5 x+bump t 6 x.
Definition roof t v :=
   4*pos (11*t-v)-pos (10*t-v)-pos (8*t-v)-pos (3*t-v)-pos (t-v).
Definition diag7 t x :=
   4*tent 2 (11*t) x-tent 2 (10*t) x-tent 2 (8*t) x-tent 2 (3*t) x-tent 2 t x.
Definition mono (a:point) := Bool.eqb (m2 (fst a)) (m2 (snd a)).

Lemma axis_lines t x :
  0<=axis7 t x /\ Z.abs x-2*t<=axis7 t x /\ 2*Z.abs x-5*t<=axis7 t x /\
  3*Z.abs x-9*t<=axis7 t x /\ 4*Z.abs x-14*t<=axis7 t x /\
  5*Z.abs x-20*t<=axis7 t x.
Proof.
  assert (B:forall k,0<=bump t k x /\ Z.abs x-k*t<=bump t k x)
       by (intros k;unfold bump,pos;lia).
  pose proof (B 2). pose proof (B 3). pose proof (B 4). pose proof (B 5).
  pose proof (B 6). unfold axis7. lia.
Qed.
Lemma roof_lines t v : 0<=t -> 0<=v ->
  (v<=t /\ roof t v=22*t) \/
  (t<=v<=3*t /\ roof t v=23*t-v) \/
  (3*t<=v<=8*t /\ roof t v=26*t-2*v) \/
  (8*t<=v<=10*t /\ roof t v=34*t-3*v) \/
  (10*t<=v<=11*t /\ roof t v=44*t-4*v) \/
  (11*t<=v /\ roof t v=0).
Proof.
  intros T V. unfold roof,pos. destruct (Z_le_dec v t);[left;lia|right].
  destruct (Z_le_dec v (3*t));[left;lia|right].
  destruct (Z_le_dec v (8*t));[left;lia|right].
  destruct (Z_le_dec v (10*t));[left;lia|right].
  destruct (Z_le_dec v (11*t));[left;lia|right;lia].
Qed.
Lemma diag7_value t x :
  diag7 t x=if m2 x then roof t (Z.abs x) else 0.
Proof. unfold diag7,tent,m2,roof. destruct (x mod 2=?0);[reflexivity|ring]. Qed.
Lemma diag7_pos t x : 0<=t -> 0<=diag7 t x.
Proof. intro T. rewrite diag7_value. destruct (m2 x);[|lia]. pose proof (roof_lines _ _ T (Z.abs_nonneg x)). lia. Qed.

Lemma quadrant t a b : 0<=t -> 0<=b<=a -> a<=7*t ->
   38*t <= axis7 t a+axis7 t b+roof t (a+b)+roof t (a-b).
Proof.
  intros T X Y. pose proof (axis_lines t a) as A. pose proof (axis_lines t b) as B.
  rewrite Z.abs_eq in A,B by lia.
  pose proof (roof_lines _ (a+b) T ltac:(lia)) as C.
  pose proof (roof_lines _ (a-b) T ltac:(lia)) as D.
  destruct C as [C|[C|[C|[C|[C|C]]]]];
    destruct D as [D|[D|[D|[D|[D|D]]]]];lia.
Qed.
Lemma axis_abs t x : axis7 t (Z.abs x)=axis7 t x.
Proof. unfold axis7,bump. now rewrite Z.abs_eq by lia. Qed.
Lemma four_lines t x y : 0<=t -> -7*t<=x<=7*t -> -7*t<=y<=7*t ->
   38*t <= axis7 t x+axis7 t y+roof t (Z.abs (x+y))+roof t (Z.abs (x-y)).
Proof.
  intros T X Y.
  assert (R:(Z.abs (x+y)=Z.abs x+Z.abs y /\
            (Z.abs (x-y)=Z.abs x-Z.abs y \/ Z.abs (x-y)=Z.abs y-Z.abs x)) \/
            (Z.abs (x-y)=Z.abs x+Z.abs y /\
            (Z.abs (x+y)=Z.abs x-Z.abs y \/ Z.abs (x+y)=Z.abs y-Z.abs x))) by lia.
  destruct R as [[C [D|D]]|[C [D|D]]];
    first [pose proof (quadrant _ (Z.abs x) (Z.abs y) T ltac:(lia) ltac:(lia)) as Q |
           pose proof (quadrant _ (Z.abs y) (Z.abs x) T ltac:(lia) ltac:(lia)) as Q];
    rewrite !axis_abs in Q; rewrite C,D;
    try rewrite (Z.add_comm (Z.abs x) (Z.abs y)) in *; lia.
Qed.

Lemma bump_sum b k : 0<=k<=7 ->
  total (levels (28*b)) (fun i=>bump (2*z b) k (i-14*z b)) =
    (14*z b-2*k*z b)*(14*z b-2*k*z b).
Proof.
  intro K. set (r:=14*z b-2*k*z b).
  transitivity (total (levels (28*b)) (fun i=>pos (r-i)+pos (i-(28*z b-r)))).
  - apply sum_ext. intros i _. unfold bump,r,pos.
    replace (k*(2*z b)) with (2*k*z b) by ring. assert (0<=2*k*z b) by nia. lia.
  - assert (B:0<=r<=14*z b) by (unfold r;nia).
    rewrite sum_add.
    pose proof (falling (28*b) r ltac:(lia)) as F.
    pose proof (rising (28*b) (28*z b-r) ltac:(lia)) as R.
    unfold pos in F at 2 3. rewrite !Z.max_l in F by lia.
    unfold pos in R at 2 3. rewrite !Z.max_r in R by lia. nia.
Qed.
Lemma axis7_sum b : total (levels (28*b)) (fun i=>axis7 (2*z b) (i-14*z b)) =
     220*z b*z b.
Proof. unfold axis7. rewrite !sum_add,!bump_sum by lia. ring. Qed.
Lemma even_tents b k : 0<=k<=14 ->
  total (span (28*b)) (tent 2 (k*(2*z b))) = 2*k*k*z b*z b.
Proof.
  intros K. rewrite span_even by (intro;apply tent_sym;lia).
  rewrite tent0 by nia. replace (28*b)%nat with (2*(14*b))%nat by lia.
  rewrite step2. pose proof (tent_formula 2 (k*(2*z b)) (14*b)
     ltac:(lia) ltac:(nia) ltac:(nia)) as E.
  replace (k*(2*z b) mod 2) with 0 in E by
     (replace (k*(2*z b)) with (k*z b*2) by ring;now rewrite Z.mod_mul by lia).
  nia.
Qed.
Lemma diag7_sum b : total (span (28*b)) (diag7 (2*z b)) = 620*z b*z b.
Proof.
  unfold diag7. rewrite !sum_sub,sum_mul,!even_tents by lia.
  pose proof (even_tents b 1 ltac:(lia)) as E. rewrite Z.mul_1_l in E. rewrite E. ring.
Qed.
Lemma even_diag x y b : m2 x=m2 y ->
   m2 (x+y-28*b)=true /\ m2 (x-y)=true.
Proof.
  unfold m2. intro H. assert (E:x mod 2=y mod 2).
  { pose proof (Z.mod_pos_bound x 2 ltac:(lia)). pose proof (Z.mod_pos_bound y 2 ltac:(lia)).
    destruct (x mod 2=?0) eqn:X;destruct (y mod 2=?0) eqn:Y;try discriminate.
    - apply Z.eqb_eq in X,Y. lia.
    - apply Z.eqb_neq in X,Y. lia. }
  pose proof (Z.div_mod x 2 ltac:(lia)). pose proof (Z.div_mod y 2 ltac:(lia)).
  split;apply Z.eqb_eq;apply Z.mod_divide;[lia|exists (x/2+y/2+x mod 2-14*b);lia|lia|exists (x/2-y/2);lia].
Qed.
(* An odd-row site in an even column also spends its row weight.
   The cap on credit keeps the complementary weight nonnegative
   even for indices outside the board. *)
Definition credit b i := Z.min (152*b) (axis7 (2*b) (i-14*b)).
Definition extra b (a:point) :=
    if mono a then 0 else credit b (snd a).
Lemma credit_bounds b i : 0<=b -> 0<=credit b i<=152*b.
Proof. intro B. pose proof (axis_lines (2*b) (i-14*b)). unfold credit. lia. Qed.
Lemma extra_pos b a : 0<=b -> 0<=extra b a.
Proof. intros B. unfold extra. destruct (mono a); [lia|apply credit_bounds;assumption]. Qed.
Lemma credit_lower b i : 0<=b -> 1<=i<=28*b ->
   3*Z.abs (i-14*b)-18*b<=credit b i.
Proof. intros B I. pose proof (axis_lines (2*b) (i-14*b)). unfold credit. lia. Qed.

Lemma paid b p : inside (28*b) p ->
  76*z b*bit (mono p) + extra (z b) p <= axis7 (2*z b) (fst p-14*z b)+axis7 (2*z b) (snd p-14*z b)
           +diag7 (2*z b) (sum_line (7*z b) p)+diag7 (2*z b) (diff_line p).
Proof.
  intros I. unfold inside in I. unfold bit,extra.
  destruct (mono p) eqn:M.
  - unfold mono in M. apply Bool.eqb_prop in M.
    destruct (even_diag _ _ (z b) M) as [A B]. rewrite !diag7_value.
    unfold sum_line,diff_line. replace (4*(7*z b)) with (28*z b) by ring. rewrite A,B.
    pose proof (four_lines (2*z b) (fst p-14*z b) (snd p-14*z b)
       ltac:(lia) ltac:(lia) ltac:(lia)) as L.
    replace (fst p-14*z b+(snd p-14*z b)) with (fst p+snd p-28*z b) in L by ring.
    replace (fst p-14*z b-(snd p-14*z b)) with (fst p-snd p) in L by ring. lia.
  - pose proof (proj1 (axis_lines (2*z b) (fst p-14*z b))).
    pose proof (proj1 (axis_lines (2*z b) (snd p-14*z b))).
    pose proof (diag7_pos (2*z b) (sum_line (7*z b) p) ltac:(lia)).
    pose proof (diag7_pos (2*z b) (diff_line p) ltac:(lia)). unfold credit. lia.
Qed.

Theorem weighted_checker b s : (0<b)%nat -> legal (28*b) s ->
     76*z b*pop s mono+total s (extra (z b)) <= 3360*z b*z b.
Proof.
  intros Positive L.
  assert (FX:line_form fst).
  { intros a d c A B. unfold area. rewrite A in B. rewrite A,B. ring. }
  assert (FY:line_form snd).
  { intros a d c A B. unfold area. rewrite A in B. rewrite A,B. ring. }
  assert (FS:line_form (sum_line (7*z b))).
  { intros a d c A B. unfold sum_line in *. unfold area.
    replace (fst a) with (fst c+snd c-snd a) by lia.
    replace (fst d) with (fst c+snd c-snd d) by lia. ring. }
  assert (FD:line_form diff_line).
  { intros a d c A B. unfold diff_line in *. unfold area.
    replace (fst a) with (fst c-snd c+snd a) by lia.
    replace (fst d) with (fst c-snd c+snd d) by lia. ring. }
  assert (AN:forall i,0<=axis7 (2*z b) (i-14*z b)) by (intro i;apply axis_lines).
  assert (DN:forall i,0<=diag7 (2*z b) i) by (intro i;apply diag7_pos;lia).
  pose proof (weighted_family _ _ _ _ (levels (28*b)) L FX AN
    ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as X.
  pose proof (weighted_family _ _ _ _ (levels (28*b)) L FY AN
    ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as Y.
  pose proof (weighted_family _ _ _ _ (span (28*b)) L FS DN
    ltac:(intros p H;apply span_ok;unfold sum_line,inside in *;lia)) as S.
  pose proof (weighted_family _ _ _ _ (span (28*b)) L FD DN
    ltac:(intros p H;apply span_ok;unfold diff_line,inside in *;lia)) as D.
  assert (H:total s (fun p=>76*z b*bit (mono p)+extra (z b) p) <=
    total s (fun p=>axis7 (2*z b) (fst p-14*z b)+axis7 (2*z b) (snd p-14*z b)
        +diag7 (2*z b) (sum_line (7*z b) p)+diag7 (2*z b) (diff_line p))).
  { apply sum_le. intros p I. apply paid. exact (proj1 (proj2 L) p I). }
  rewrite sum_add,sum_mul,pop_sum,!sum_add in H.
  rewrite axis7_sum in X,Y. rewrite diag7_sum in S,D. nia.
Qed.
Theorem checker_exact b s : (0<b)%nat -> legal (28*b) s ->
     19*pop s mono <= 30*(28*z b).
Proof.
  intros B L. pose proof (weighted_checker b s B L).
  pose proof (sum_pos s (extra (z b)) ltac:(intros;apply extra_pos;lia)). nia.
Qed.
Print Assumptions weighted_checker.

Lemma larger_square n m s : (n<=m)%nat -> legal n s -> legal m s.
Proof.
  intros H [D [B C]]. split;[assumption|]. split;[|assumption].
  intros p I. specialize (B p I). unfold inside in *. lia.
Qed.
Theorem checker_general n s : (0<n)%nat -> legal n s ->
   19*pop s mono <= 30*(z n+27).
Proof.
  intros N L. set (b:=Z.to_nat ((z n+27)/28)).
  assert (E : z n<=28*z b<=z n+27).
  { unfold b. pose proof (Z.div_mod (z n+27) 28 ltac:(lia)).
    pose proof (Z.mod_pos_bound (z n+27) 28 ltac:(lia)). lia. }
  pose proof (checker_exact b s ltac:(lia)
     (larger_square n (28*b) s ltac:(lia) L)). lia.
Qed.
Print Assumptions checker_general.
