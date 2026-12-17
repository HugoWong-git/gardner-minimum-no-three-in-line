(* Two completions on the same board. The first cap forces dots into the
   middle columns. Their affine image seeds the even-even class. *)
From Coq Require Import ZArith Lia List Bool.
Require Import LargeGrid Finite Charges Packing Fill ThreeSizes Lift Average Checker.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Definition size p := Z.to_nat (4*p).
Definition outer p x := (x<=?p) || (3*p<?x).
Definition oddlevel x := negb (m2 x).
Definition both (f g:Z->bool) (a:point) := f (fst a) && g (snd a).
Definition neither (f g:Z->bool) (a:point) := negb (f (fst a)) && negb (g (snd a)).
Definition middle p := neither (outer p) oddlevel.
Definition shift p (a:point) := (2*(fst a-p), snd a).
Definition transfer p s := map (shift p) (filter (middle p) s).

Lemma fixed_column : line_form fst.
Proof. intros a b c A B. unfold area. rewrite A in B. rewrite A,B. ring. Qed.
Lemma fixed_row : line_form snd.
Proof. intros a b c A B. unfold area. rewrite A in B. rewrite A,B. ring. Qed.

Lemma balance n s f g : legal n s ->
  total (levels n) (fun i=>bit (f i)) + total (levels n) (fun i=>bit (g i))=z n ->
  z (length s)+pop s (both f g) - pop s (neither f g) <= 2*z n.
Proof.
  intros L E.
  pose proof (weighted_family _ _ _ (fun i=>bit (f i)) (levels n) L fixed_column
     ltac:(intros t;unfold bit;destruct (f t);lia)
     ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as X.
  pose proof (weighted_family _ _ _ (fun i=>bit (g i)) (levels n) L fixed_row
     ltac:(intros t;unfold bit;destruct (g t);lia)
     ltac:(intros p H;apply level_ok;unfold inside in H;lia)) as Y.
  assert (H:total s (fun p=>1+bit (both f g p)-bit (neither f g p)) =
     total s (fun p=>bit (f (fst p))+bit (g (snd p)))).
  { apply sum_ext. intros p _. unfold both,neither,bit.
    destruct (f (fst p)),(g (snd p));reflexivity. }
  rewrite sum_sub,!sum_add,sum_const,!pop_sum in H. cbv beta in X,Y. rewrite pop_sum in X,Y. lia.
Qed.
Lemma even_count b : total (levels (2*b)) (fun i=>bit (m2 i))=z b.
Proof.
  induction b as [|b IH];[reflexivity|].
  replace (2*S b)%nat with (S (S (2*b))) by lia.
  rewrite !sum_next,IH. replace (z (S (S (2*b)))) with (2*z (S b)) by lia.
  rewrite factor_two. rewrite (mod2_eq (z (S (2*b))) 1 (z b)) by lia.
  change (bit (m2 1)) with 0. change (bit true) with 1. lia.
Qed.
Lemma parity_counts p : 0<p ->
  total (levels (size p)) (fun i=>bit (m2 i))=2*p /\
  total (levels (size p)) (fun i=>bit (oddlevel i))=2*p.
Proof.
  intros P. assert (A:total (levels (size p)) (fun i=>bit (m2 i))=2*p).
  { replace (size p) with (2*(Z.to_nat (2*p)))%nat by (unfold size;lia).
    rewrite even_count,Z2Nat.id by lia. reflexivity. }
  split;[assumption|]. transitivity (total (levels (size p)) (fun i=>1-bit (m2 i))).
  - apply sum_ext. intros i _. unfold oddlevel,bit. destruct (m2 i);reflexivity.
  - rewrite sum_sub,sum_const,levels_len,A. unfold size. lia.
Qed.
Lemma upto n r : 0<=r<=z n ->
    total (levels n) (fun i=>bit (i<=?r))=r.
Proof.
  revert r. induction n as [|n IH]; intros r R.
  - change (0=r). lia.
  - rewrite sum_next. destruct (Z_le_dec r (z n)).
    + rewrite IH by lia. assert (T:(z (S n)<=?r)=false) by (apply Z.leb_gt;lia). rewrite T. change (bit false) with 0. lia.
    + assert (A:total (levels n) (fun i=>bit (i<=?r))=total (levels n) (fun _=>1)).
      { apply sum_ext. intros i I. apply level_ok in I.
        assert (T:(i<=?r)=true) by (apply Z.leb_le;lia). rewrite T. reflexivity. }
      rewrite A,sum_const,levels_len. assert (T:(z (S n)<=?r)=true) by (apply Z.leb_le;lia).
      rewrite T. change (bit true) with 1. lia.
Qed.
Lemma outer_count p : 0<p ->
  total (levels (size p)) (fun i=>bit (outer p i))=2*p.
Proof.
  intros P. transitivity (total (levels (size p)) (fun i=>bit (i<=?p)+1-bit (i<=?3*p))).
  - apply sum_ext. intros i _. unfold outer,bit.
    destruct (i<=?p) eqn:A;destruct (3*p<?i) eqn:B; destruct (i<=?3*p) eqn:C;
    first [apply Z.leb_le in A | apply Z.leb_gt in A];
    first [apply Z.ltb_lt in B | apply Z.ltb_ge in B];
    first [apply Z.leb_le in C | apply Z.leb_gt in C];cbn;lia.
  - rewrite sum_sub,sum_add,sum_const,levels_len,!upto by (unfold size;lia).
    unfold size. lia.
Qed.

Lemma shift_inj p x y : shift p x=shift p y -> x=y.
Proof.
  intros H. pose proof (f_equal (@fst Z Z) H) as I. pose proof (f_equal (@snd Z Z) H) as J.
  destruct x as [a b],y as [c d]. unfold shift in I,J. cbn [fst snd] in I,J. f_equal;lia.
Qed.
Lemma transfer_ok p s : 0<p -> legal (size p) s ->
  legal (size p) (transfer p s) /\ (forall x,In x (transfer p s)->even_points x=true).
Proof.
  intros P [D [I A]].
  assert (T:forall x, In x (filter (middle p) s) ->
     In x s /\ p<fst x<=3*p /\ m2 (snd x)=true).
  { intros x H. rewrite filter_In in H. unfold middle,neither,outer,oddlevel in H.
    rewrite andb_true_iff,negb_involutive,negb_true_iff,orb_false_iff,
        Z.leb_gt,Z.ltb_ge in H. tauto. }
  split;[split|].
  - apply distinct_map;[now apply NoDup_filter|]. intros x y _ _. apply shift_inj.
  - split.
    + intros x H. apply in_map_iff in H as [u [<- U]]. destruct (T u U) as [B [C _]].
      specialize (I u B). unfold inside,shift,size in *. cbn [fst snd]. lia.
    + intros x y w H K J. apply in_map_iff in H as [u [<- U]].
      apply in_map_iff in K as [v [<- V]]. apply in_map_iff in J as [r [<- R]].
      intros B C E. specialize (A u v r (proj1 (T u U)) (proj1 (T v V)) (proj1 (T r R))
        ltac:(congruence) ltac:(congruence) ltac:(congruence)).
      replace (area (shift p u) (shift p v) (shift p r)) with (2*area u v r)
        by (unfold area,shift;cbn [fst snd];ring). lia.
  - intros x H. apply in_map_iff in H as [u [<- U]]. destruct (T u U) as [_ [_ J]].
    unfold even_points,shift. cbn [fst snd]. now rewrite factor_two,J.
Qed.

Lemma color_partition s :
  pop s mono=pop s (both m2 m2)+pop s (neither m2 m2).
Proof.
  rewrite <- !pop_sum,<-sum_add. apply sum_ext. intros a _.
  unfold bit,mono,both,neither. destruct (m2 (fst a)),(m2 (snd a));reflexivity.
Qed.

Theorem coupled p t a b : goodprime p -> complete (size p) a -> complete (size p) b ->
  incl (seed p t) a -> incl (transfer p a) b ->
  2*z (length (seed p t))+2*z (length a)+z (length b) <= 24*p+pop b mono.
Proof.
  intros P [A _] [B _] I J.
  destruct (seed_ok p t P) as [[N _] S]. pose proof (proj2 P) as G.
  destruct (parity_counts p ltac:(lia)) as [E O]. pose proof (outer_count p ltac:(lia)) as R.
  assert (H:z (size p)=4*p) by (unfold size;lia).
  pose proof (balance _ _ (outer p) oddlevel A ltac:(lia)) as X.
  pose proof (balance _ _ m2 m2 B ltac:(lia)) as Y.
  assert (L:z (length (seed p t))<=pop a (both (outer p) oddlevel)).
  { apply (enough_points _ _ _ N I). intros x K. destruct (S x K) as [C W].
    unfold both,outer,oddlevel,m2. rewrite andb_true_iff,negb_true_iff,Z.eqb_neq,
       orb_true_iff,Z.leb_le,Z.ltb_lt. tauto. }
  destruct (transfer_ok p a ltac:(lia) A) as [[D _] F].
  pose proof (enough_points _ _ _ D J F) as Q. unfold transfer in Q. rewrite length_map in Q.
  change (pop a (middle p)<=pop b (both m2 m2)) in Q. unfold middle in Q.
  rewrite color_partition. lia.
Qed.
Theorem two_completions p : goodprime p -> exists a b, complete (size p) a /\
  complete (size p) b /\
  62*(p-1)+18*z (length a)+9*z (length b) <= 216*p+9*pop b mono.
Proof.
  intros P. destruct (shifted_seed _ P) as [t [U [S [_ H]]]].
  destruct (extend _ _ S) as [a [A I]].
  destruct (transfer_ok p a ltac:(pose proof (proj2 P);lia) (proj1 A)) as [T _].
  destruct (extend _ _ T) as [b [B J]].
  exists a,b. split;[assumption|]. split;[assumption|].
  pose proof (coupled p t a b P A B I J). lia.
Qed.
Theorem prime_grid p : goodprime p ->
  exists s,complete (size p) s /\ 1026*z (length s)<=2003*(4*p)+16936.
Proof.
  intros P. destruct (two_completions _ P) as [a [b [A [B E]]]].
  assert (N:z (size p)=4*p) by (unfold size;pose proof (proj2 P);lia).
  pose proof (checker_general (size p) b ltac:(pose proof (proj2 P);lia) (proj1 B)).
  destruct (Z_le_dec (z (length a)) (z (length b)));
    [exists a|exists b];split;try assumption;lia.
Qed.
Print Assumptions coupled.
Print Assumptions two_completions.
Print Assumptions prime_grid.

(* This finite statement permits any convenient prime below a quarter
   of the new side. No postulate concerning prime gaps is needed here. *)
Lemma extra_lines n m b (f:point->Z) : (m<=n)%nat -> legal n b ->
  line_form f -> (forall a,inside n a->1<=f a<=z n) ->
  pop b (fun a=>z m<?f a)<=2*(z n-z m).
Proof.
  intros M B F R.
  assert (W:total (levels n) (fun i=>bit (z m<?i))=z n-z m).
  { transitivity (total (levels n) (fun i=>1-bit (i<=?z m))).
    - apply sum_ext. intros i _. unfold bit.
      destruct (Z_le_dec i (z m)).
      + assert ((z m<?i)=false) by (apply Z.ltb_ge;lia).
        assert ((i<=?z m)=true) by (apply Z.leb_le;lia). now rewrite H,H0.
      + assert ((z m<?i)=true) by (apply Z.ltb_lt;lia).
        assert ((i<=?z m)=false) by (apply Z.leb_gt;lia). now rewrite H,H0.
    - rewrite sum_sub,sum_const,levels_len,upto by lia. lia. }
  rewrite <- W,<- pop_sum. apply (weighted_family n b f (fun i=>bit (z m<?i)) _ B F).
  - intro t. unfold bit. destruct (z m<?t);lia.
  - intros a A. apply level_ok. now apply R.
Qed.
Theorem pad m n a : (m<=n)%nat -> complete m a ->
  exists b, complete n b /\ z (length b)<=z (length a)+4*(z n-z m).
Proof.
  intros M [A H]. destruct (extend _ _ (larger_square _ _ _ M A)) as [b [B I]].
  exists b. split;[assumption|]. destruct B as [B _].
  pose proof (extra_lines _ _ _ fst M B fixed_column ltac:(intros p J;unfold inside in J;lia)) as X.
  pose proof (extra_lines _ _ _ snd M B fixed_row ltac:(intros p J;unfold inside in J;lia)) as Y.
  assert (Q:pop b (fun p=>member p a)<=z (length a)).
  { unfold pop. apply Nat2Z.inj_le. apply NoDup_incl_length.
    - apply NoDup_filter. exact (proj1 B).
    - intros p J. apply filter_In in J as [_ E]. now apply member_iff. }
  assert (S:total b (fun _=>1)<= total b (fun p=>bit (member p a)+
         bit (z m<?fst p)+bit (z m<?snd p))).
  { apply sum_le. intros p J. pose proof (proj1 (proj2 B) p J) as L.
    unfold bit. destruct (member p a) eqn:E;destruct (z m<?fst p) eqn:U;
       destruct (z m<?snd p) eqn:V;try lia.
    apply Z.ltb_ge in U,V.
    assert (Z:inside m p) by (unfold inside in *;lia).
    destruct (H p Z) as [K|[x [y [K [T [D G]]]]]].
    - apply member_iff in K. congruence.
    - exfalso. apply (proj2 (proj2 B) x y p (I _ K) (I _ T) J D).
      + intros ->. apply member_iff in K. congruence.
      + intros ->. apply member_iff in T. congruence.
      + assumption. }
  rewrite sum_const,!sum_add,!pop_sum in S. lia.
Qed.
Theorem every_larger_side p n : goodprime p -> 4*p<=z n ->
  exists s, complete n s /\ 1026*z (length s)<=2003*z n+2101*(z n-4*p)+16936.
Proof.
  intros P H. destruct (prime_grid p P) as [a [A K]].
  assert (R:z (size p)=4*p) by (unfold size;pose proof (proj2 P);lia).
  destruct (pad (size p) n a ltac:(lia) A) as [s [S U]].
  exists s. split;[assumption|]. lia.
Qed.
Print Assumptions pad.
Print Assumptions every_larger_side.
