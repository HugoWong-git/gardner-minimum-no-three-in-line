(* What remains to be supplied to the two general results.
   The finite certificate and prime estimates are explicit hypotheses.
   No computation on a 40,000 by 40,000 grid takes place in Coq. *)
From Coq Require Import List ZArith Znumtheory Lia Bool.
Require Import LargeGrid Lift Band Interval.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Definition edge (x:point) := Z.max (fst x) (snd x).
Definition prefix (m:nat) (s:list point) := filter (fits_grid m) s.

(* On visiting a new site, only dots already inside its square may
   serve as blockers. A later pair must never justify an earlier site. *)
Definition early_cover (n:nat) (s:list point) :=
  forall x, inside n x -> In x s \/
    exists a b, In a s /\ In b s /\ a <> b /\ area a b x = 0 /\
                edge a <= edge x /\ edge b <= edge x.

Lemma in_prefix m x s : In x (prefix m s) <-> In x s /\ edge x <= z m.
Proof.
  unfold prefix, fits_grid, edge.
  rewrite filter_In, andb_true_iff, !Z.leb_le, Z.max_lub_iff. tauto.
Qed.

Theorem prefixes_complete n s :
  legal n s -> early_cover n s ->
  forall m, z m <= z n -> complete m (prefix m s).
Proof.
  intros [D [I A]] C m H. split.
  - split; [apply NoDup_filter;assumption|]. split.
    + intros x X. apply in_prefix in X as [X F].
      specialize (I x X). unfold inside, edge in *. lia.
    + intros a b x U V W. apply in_prefix in U,V,W. now apply A;tauto.
  - intros x X. assert (R : edge x <= z m) by (unfold edge,inside in *;lia).
    destruct (C x ltac:(unfold inside in *; lia)) as [Y|[a [b [U [V [B [G [E F]]]]]]]].
    + left. now apply in_prefix.
    + right. exists a,b. rewrite !in_prefix. repeat split;try assumption;lia.
Qed.

Definition last_side := Z.to_nat 40000.
Definition list_certificate (s:list point) :=
  legal last_side s /\ early_cover last_side s /\ z (length s) <= 57500 /\
  (forall m, 3 <= z m <= 40000 -> 5*z (length (prefix m s)) <= 8*z m).

Lemma list_range s : list_certificate s -> forall n, 3<=z n<=50000 -> fits n.
Proof.
  intros [L [E [T R]]] n N.
  assert (W:z last_side=40000) by (unfold last_side;lia).
  destruct (Z_le_dec (z n) 40000).
  - exists (prefix n s). split.
    + apply (prefixes_complete last_side);assumption || lia.
    + specialize (R n ltac:(lia)). lia.
  - apply (prefix_extension n s);try assumption;try lia.
    split;[assumption|]. intros x X. destruct (E x X) as [Y|[a [b Q]]].
    + now left.
    + right. exists a,b. tauto.
Qed.

(* Dusart's interval at x = 999 n / 4000, weakening the upper
   endpoint to x (1 + 1/2500) using log x > 10. *)
Definition prime_window := forall n:nat, 1600000<=z n ->
  exists p, prime p /\ 999*z n < 4000*p /\ 2500*4000*p <= 2501*999*z n.

Theorem all_sides :
  (exists s, list_certificate s) -> prime_window -> forall n, 3<=z n -> fits n.
Proof.
  intros [s S] P n N. destruct (Z_le_dec (z n) 50000).
  - apply (list_range s S). lia.
  - destruct (Z_le_dec (z n) 1600000).
    + apply finite_bridge. lia.
    + destruct (P n ltac:(lia)) as [p [U [V W]]].
      apply (large_side p);[lia|split;[assumption|lia]|lia|lia].
Qed.

(* A consequence of the prime number theorem, used separately.
   This statement asks for a prime in every sufficiently large
   relative interval ending at n/4, for each fixed 1/k. *)
Definition relative_primes := forall k:Z, 2<=k -> exists N:Z,
  forall n:nat, N <= z n -> exists p, goodprime p /\ 4*p<=z n /\ k*(z n-4*p)<=z n.

(* For every positive integer r, 37/19 + 1/r works eventually.
   There is no finite-list hypothesis in this statement. *)
Theorem eventual_ratio : relative_primes -> forall r:Z, 1<=r -> exists N:Z,
  forall n:nat, N <= z n -> exists s, complete n s /\
    19*r*z (length s) <= (37*r+19)*z n.
Proof.
  intros P r R. destruct (P (2*r) ltac:(lia)) as [K H].
  exists (Z.max K (100*r)). intros n B.
  destruct (H n ltac:(lia)) as [p [G [X Y]]].
  pose proof (proj2 G).
  destruct (uniform_bound p n G ltac:(lia)) as [s [S C]].
  rewrite Z.max_l in C by lia. exists s. split;[assumption|].
  pose proof (Z.mul_le_mono_nonneg_l _ _ r ltac:(lia) C).
  nia.
Qed.

Print Assumptions prefixes_complete.
Print Assumptions all_sides.
Print Assumptions eventual_ratio.
