(* Total weights of the four families of board lines. *)
From Coq Require Import List ZArith Lia.
Require Import Finite Charges.
Local Open Scope Z_scope.
Local Notation z := Z.of_nat.

Lemma base4 t : base (4*t+1) = 0 /\ base (4*t+2) = 3 /\
                base (4*t+3) = 0 /\ base (4*t+4) = 7.
Proof.
  unfold base,m4,m2.
  assert (M : forall a, (4*t+a) mod 4 = a mod 4 /\ (4*t+a) mod 2 = a mod 2).
  { intros a. split.
    - replace (4*t+a) with (a+t*4) by ring. now rewrite Z.mod_add by lia.
    - replace (4*t+a) with (a+(2*t)*2) by ring. now rewrite Z.mod_add by lia. }
  rewrite (proj1 (M 1)),(proj1 (M 2)),(proj1 (M 3)),(proj1 (M 4)),
          (proj2 (M 1)),(proj2 (M 2)),(proj2 (M 3)),(proj2 (M 4)).
  vm_compute. tauto.
Qed.

Lemma bases n : total (levels (4*n)) base = 10*z n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  replace (4*S n)%nat with (S (S (S (S (4*n))))) by lia.
  rewrite !sum_next,IH.
  replace (z (S (S (S (S (4*n)))))) with (4*z n+4) by lia.
  replace (z (S (S (S (4*n))))) with (4*z n+3) by lia.
  replace (z (S (S (4*n)))) with (4*z n+2) by lia.
  replace (z (S (4*n))) with (4*z n+1) by lia.
  pose proof (base4 (z n)). lia.
Qed.

Lemma falling k r : 0<=r ->
  2*total (levels k) (fun i=>pos (r-i)) =
  r*(r-1) - pos (r-z k)*(pos (r-z k)-1).
Proof.
  intros R. induction k as [|k IH].
  - change (2*0 = r*(r-1) - pos (r-0)*(pos (r-0)-1)).
    unfold pos. rewrite Z.sub_0_r, Z.max_r by lia. ring.
  - rewrite sum_next,Nat2Z.inj_succ. unfold pos in *.
    destruct (Z_le_dec r (z k)).
    + rewrite !Z.max_l in * by lia. nia.
    + rewrite !Z.max_r in * by lia. nia.
Qed.
Lemma rising k r : 0<=r ->
  2*total (levels k) (fun i=>pos (i-r)) = pos (z k-r)*(pos (z k-r)+1).
Proof.
  intros R. induction k as [|k IH].
  - change (2*0=pos (0-r)*(pos (0-r)+1)). unfold pos. rewrite Z.max_l by lia. ring.
  - rewrite sum_next,Nat2Z.inj_succ. unfold pos in *.
    destruct (Z_le_dec (z k) (r-1)).
    + rewrite !Z.max_l in * by lia. nia.
    + rewrite !Z.max_r in * by lia. nia.
Qed.

Lemma sum_axis n : total (levels (4*n)) (axis (z n)) = 22*z n*z n.
Proof.
  assert (B : forall i, axis (z n) i = 2*z n * base i +
      2*pos (z n-i) + 2*pos (i-3*z n)).
  { intros i. unfold axis,high,pos. lia. }
  transitivity (total (levels (4*n))
      (fun i=>2*z n * base i + 2*pos (z n-i) + 2*pos (i-3*z n))).
  - apply sum_ext. intros i _. apply B.
  - rewrite !sum_add,!sum_mul,bases,falling,rising by lia.
    unfold pos. rewrite Z.max_l by lia. rewrite Z.max_r by lia.
    rewrite Nat2Z.inj_mul. change (z 4) with 4. ring.
Qed.

Print Assumptions sum_axis.

Lemma tent_sym k r t : 0<k -> tent k r (-t) = tent k r t.
Proof.
  intros K. unfold tent. rewrite Z.abs_opp.
  assert (E : (-t mod k =? 0) = (t mod k =? 0)).
  { apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq,!Z.mod_divide by lia.
    split; intros [q H]; exists (-q); nia. }
  rewrite E. reflexivity.
Qed.
Lemma tent0 k r : 0<k -> 0<=r -> tent k r 0 = r.
Proof.
  intros K R. unfold tent,pos. rewrite Z.mod_0_l by lia.
  change (Z.max 0 (r-0)=r). lia.
Qed.
Lemma tent_step k r q a : 0<k -> 0<=q -> 0<=a ->
  tent k r (k*q+a) = if (a mod k =? 0) then pos (r-(k*q+a)) else 0.
Proof.
  intros K Q A. unfold tent. rewrite Z.abs_eq by nia.
  replace ((k*q+a) mod k) with (a mod k).
  - reflexivity.
  - replace (k*q+a) with (a+q*k) by ring. now rewrite Z.mod_add by lia.
Qed.

Lemma step4 k r : total (levels (4*k)) (tent 4 r) =
  total (levels k) (fun j=>pos (r-4*j)).
Proof.
  induction k as [|k IH]; [reflexivity|].
  replace (4*S k)%nat with (S (S (S (S (4*k))))) by lia.
  rewrite !sum_next,IH.
  replace (z (S (S (S (S (4*k)))))) with (4*z k+4) by lia.
  replace (z (S (S (S (4*k))))) with (4*z k+3) by lia.
  replace (z (S (S (4*k)))) with (4*z k+2) by lia.
  replace (z (S (4*k))) with (4*z k+1) by lia.
  rewrite !tent_step by lia.
  change (1 mod 4 =? 0) with false. change (2 mod 4 =? 0) with false.
  change (3 mod 4 =? 0) with false. change (4 mod 4 =? 0) with true.
  replace (4*z k+4) with (4*z (S k)) by lia. lia.
Qed.
Lemma step2 k r : total (levels (2*k)) (tent 2 r) =
  total (levels k) (fun j=>pos (r-2*j)).
Proof.
  induction k as [|k IH]; [reflexivity|].
  replace (2*S k)%nat with (S (S (2*k))) by lia.
  rewrite !sum_next,IH.
  replace (z (S (S (2*k)))) with (2*z k+2) by lia.
  replace (z (S (2*k))) with (2*z k+1) by lia.
  rewrite !tent_step by lia.
  change (1 mod 2 =? 0) with false. change (2 mod 2 =? 0) with true.
  replace (2*z k+2) with (2*z (S k)) by lia. lia.
Qed.

Lemma tail_zero (f:Z->Z) a b : (a<=b)%nat -> (forall x,z a<x -> f x=0) ->
   total (levels b) f = total (levels a) f.
Proof.
  intros L E. induction L; [reflexivity|].
  rewrite sum_next,E by lia. lia.
Qed.

Lemma tent_formula k r b : 0<k -> 0<=r -> r<=k*z b ->
    k*(r+2*total (levels b) (fun j=>pos (r-k*j))) =
      r*r + (r mod k)*(k-r mod k).
Proof.
  intros K R B. set (q:=Z.to_nat (r/k)).
  assert (Q : z q = r/k).
  { unfold q. rewrite Z2Nat.id; [reflexivity|now apply Z.div_pos]. }
  pose proof (Z.div_mod r k ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound r k K) as M.
  assert (L : (q<=b)%nat) by nia.
  rewrite (tail_zero _ _ _ L).
  - assert (A : total (levels q) (fun j=>pos (r-k*j)) =
        total (levels q) (fun j=> r-k*j)).
    { apply sum_ext. intros j I. apply level_ok in I. unfold pos. rewrite Z.max_r by nia. reflexivity. }
    rewrite A,sum_sub,sum_const,sum_mul,levels_len.
    pose proof (triangular q) as T.
    replace (2*(r*z q-k*total (levels q) (fun i=>i))) with
      (2*r*z q-k*(z q*(z q+1))) by (rewrite <- T;ring).
    replace (r mod k) with (r-k*z q) by nia. ring.
  - intros x X. unfold pos. rewrite Z.max_l by nia. reflexivity.
Qed.

Lemma four_sum n r : 0<=r<=4*z n ->
  4*total (span (4*n)) (tent 4 r) = r*r + (r mod 4)*(4-r mod 4).
Proof.
  intros B. rewrite span_even,tent0,step4 by (intros;try apply tent_sym;lia).
  apply tent_formula;lia.
Qed.
Lemma two_sum n :
  total (span (4*n)) (tent 2 (2*z n)) = 2*z n*z n.
Proof.
  replace (4*n)%nat with (2*(2*n))%nat by lia.
  rewrite span_even,tent0,step2 by (intros;try apply tent_sym;lia).
  pose proof (tent_formula 2 (2*z n) (2*n)%nat ltac:(lia) ltac:(lia) ltac:(lia)) as V.
  replace (2*z n mod 2) with 0 in V by
      (symmetry;apply Z.mod_divide;[lia|exists (z n); ring]).
  nia.
Qed.

Lemma sum_diagonal n :
  2*total (span (4*n)) (diagonal (z n)) <= 17*z n*z n.
Proof.
  unfold diagonal. rewrite sum_sub,sum_add,sum_sub,!sum_mul.
  pose proof (four_sum n (4*z n) ltac:(lia)) as A.
  pose proof (four_sum n (3*z n) ltac:(lia)) as B.
  pose proof (four_sum n (2*z n) ltac:(lia)) as C.
  pose proof (two_sum n) as D.
  replace (4*z n mod 4) with 0 in A by
      (symmetry;apply Z.mod_divide;[lia|exists (z n); ring]).
  pose proof (Z.mod_pos_bound (3*z n) 4 ltac:(lia)).
  pose proof (Z.mod_pos_bound (2*z n) 4 ltac:(lia)).
  nia.
Qed.
Print Assumptions sum_diagonal.
