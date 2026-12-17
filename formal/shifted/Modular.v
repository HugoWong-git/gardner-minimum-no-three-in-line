(* A prime modulus, with no unproved field axioms. A zero-area triangle
   on the lifted hyperbola has two vertices in the same rectangle. *)
From Coq Require Import ZArith Znumtheory Lia List Bool.
Require Import LargeGrid Lift.
Local Open Scope Z_scope.

Lemma short_multiple p a : 0<p -> -p<a<p -> (p|a) -> a=0.
Proof.
  intros P A [d H]. destruct (Z_lt_ge_dec d 0); [nia|].
  destruct (Z.eq_dec d 0); nia.
Qed.
Lemma nonzero p u : unit p u -> ~ (p|u).
Proof. unfold unit. intros U D. pose proof (short_multiple p u ltac:(lia) ltac:(lia) D). lia. Qed.
Lemma same_residue p u v : unit p u -> unit p v -> (p|u-v) -> u=v.
Proof.
  unfold unit. intros U V D.
  pose proof (short_multiple p (u-v) ltac:(lia) ltac:(lia) D). lia.
Qed.
Lemma product_unit p a b :
    goodprime p -> unit p a -> unit p b -> unit p ((a*b) mod p).
Proof.
  intros [P G] A B. unfold unit. pose proof (Z.mod_pos_bound (a*b) p ltac:(lia)).
  destruct (Z.eq_dec ((a*b) mod p) 0) as [E|E]; [|lia].
  apply Z.mod_divide in E;[|lia].
  destruct (prime_mult _ P _ _ E);[exfalso; now apply (nonzero p a)|exfalso;now apply (nonzero p b)].
Qed.
Lemma product_level p t u w v z :
    goodprime p -> (u*w) mod p=t -> (v*z) mod p=t -> (p | u*w-v*z).
Proof.
  intros [_ G] U V. exists ((u*w)/p-(v*z)/p).
  pose proof (Z.div_mod (u*w) p ltac:(lia)). pose proof (Z.div_mod (v*z) p ltac:(lia)). nia.
Qed.
Lemma row_mate p t a b : goodprime p -> valid p t a -> valid p t b ->
  (row a=row b <-> mate a=mate b).
Proof.
  intros P [A [B [C _]]] [D [E [F _]]].
  pose proof (product_level _ _ _ _ _ _ P C F) as H. destruct P as [P _].
  split; intro S.
  - rewrite <-S in H. rewrite <-Z.mul_sub_distr_l in H.
    destruct (prime_mult _ P _ _ H);[exfalso;now apply (nonzero p (row a))|].
    now apply (same_residue p).
  - rewrite <-S in H. rewrite <-Z.mul_sub_distr_r in H.
    destruct (prime_mult _ P _ _ H);[now apply (same_residue p)|].
    exfalso;now apply (nonzero p (mate a)).
Qed.
Lemma x_unique p t a b : goodprime p -> valid p t a -> valid p t b ->
    (p | X p a-X p b) -> row a=row b.
Proof.
  intros _ [A _] [B _] [k H]. apply (same_residue _ _ _ A B).
  exists (k-3*(ix a-ix b)). unfold X in H. nia.
Qed.
Lemma x_eq p t a b : goodprime p -> valid p t a -> valid p t b ->
    X p a = X p b -> row a=row b.
Proof.
  intros P A B H. apply (x_unique _ _ _ _ P A B). exists 0. lia.
Qed.
Lemma y_eq p t a b : goodprime p -> valid p t a -> valid p t b ->
    Y p a = Y p b -> row a=row b.
Proof.
  intros P A B H. apply (row_mate _ _ _ _ P A B).
  apply (same_residue p);[exact (proj1 (proj2 A))|exact (proj1 (proj2 B))|].
  exists (label p (mate b)-label p (mate a)+3*(iy b-iy a)).
  unfold Y,lift in H. nia.
Qed.
Lemma tile_eq p t a b : goodprime p -> valid p t a -> valid p t b ->
   X p a=X p b -> Y p a=Y p b -> a=b.
Proof.
  intros P A B H K. pose proof (x_eq _ _ _ _ P A B H) as U.
  pose proof (proj1 (row_mate _ _ _ _ P A B) U) as W.
  destruct P as [_ G]. unfold X in H. unfold Y in K. rewrite W in K.
  assert (ix a=ix b) by nia. assert (iy a=iy b) by nia.
  destruct a as [[u v] [i j]],b as [[r s] [k l]].
  unfold row,mate,ix,iy in *. cbn [fst snd] in *. congruence.
Qed.
Lemma site_inj p t a b : goodprime p -> valid p t a -> valid p t b ->
    site p a=site p b -> a=b.
Proof.
  intros P A B H. apply (tile_eq _ _ _ _ P A B).
  - apply (f_equal (@fst Z Z)) in H. unfold site in H. cbn [fst] in H. lia.
  - pose proof (coord_y _ _ _ P A). pose proof (coord_y _ _ _ P B). rewrite H in *. lia.
Qed.

Definition det p a b c :=
  (X p a-X p c)*(Y p b-Y p c) - (X p b-X p c)*(Y p a-Y p c).
Lemma det_zero p t a b c : goodprime p -> valid p t a -> valid p t b ->
   valid p t c -> area (site p a) (site p b) (site p c)=0 -> det p a b c=0.
Proof.
  intros P A B C E. pose proof (coord_y _ _ _ P A) as U.
  pose proof (coord_y _ _ _ P B) as V. pose proof (coord_y _ _ _ P C) as W.
  unfold area in E. unfold site in E,U,V,W. cbn [fst snd] in E,U,V,W.
  unfold det. nia.
Qed.
Lemma xy_mod p t a : goodprime p -> valid p t a ->
    exists h, X p a * Y p a = t+h*p.
Proof.
  intros [_ G] [A [B [C _]]].
  exists ((row a*mate a)/p + row a*(label p (mate a)+3*iy a)+3*ix a*Y p a).
  pose proof (Z.div_mod (row a*mate a) p ltac:(lia)) as H.
  rewrite C in H. unfold X,Y,lift. nia.
Qed.
Lemma algebra t p x y z u v w h i j :
  x*u=t+h*p -> y*v=t+i*p -> z*w=t+j*p ->
  (x-z)*(v-w)-(y-z)*(u-w)=0 ->
  (p | t*(x-y)*(x-z)*(y-z)).
Proof.
  intros X Y W D. exists ((x-z)*x*(i*z-j*y)-(y-z)*y*(h*z-j*x)).
  assert (E : (x-z)*x*((y*v)*z-(z*w)*y)-(y-z)*y*((x*u)*z-(z*w)*x)=0).
  { replace ((x-z)*x*(y*v*z-z*w*y)-(y-z)*y*(x*u*z-z*w*x)) with
      (x*y*z*((x-z)*(v-w)-(y-z)*(u-w))) by ring. rewrite D. ring. }
  rewrite X,Y,W in E. nia.
Qed.
Lemma repeated p t a b c : goodprime p -> valid p t a -> valid p t b ->
  valid p t c -> det p a b c=0 ->
  row a=row b \/ row a=row c \/ row b=row c.
Proof.
  intros P A B C D.
  destruct (xy_mod _ _ _ P A) as [h H]. destruct (xy_mod _ _ _ P B) as [i I].
  destruct (xy_mod _ _ _ P C) as [j J].
  pose proof (algebra _ _ _ _ _ _ _ _ _ _ _ H I J D) as E.
  destruct (prime_mult _ (proj1 P) _ _ E) as [F|F]; [|right;right;now apply (x_unique _ _ _ _ P B C)].
  destruct (prime_mult _ (proj1 P) _ _ F) as [G|G]; [|right;left;now apply (x_unique _ _ _ _ P A C)].
  destruct (prime_mult _ (proj1 P) _ _ G) as [T|T]; [|left;now apply (x_unique _ _ _ _ P A B)].
  exfalso. destruct A as [U [V [L _]]]. rewrite <-L in T.
  exact (nonzero _ _ (product_unit _ _ _ P U V) T).
Qed.
