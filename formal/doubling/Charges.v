(* Pointwise covering inequality on a square of side 4n.
   All weights have been multiplied by 2n to avoid fractions. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Definition pos (v:Z) := Z.max 0 v.
Definition m2 (i:Z) := i mod 2 =? 0.
Definition m4 (i:Z) := i mod 4 =? 0.
Definition base i := if m4 i then 7 else if m2 i then 3 else 0.
Definition high n x := pos (2*Z.abs x-2*n).
Definition axis n i := 2*n*base i + high n (i-2*n).
Definition tent k r t := if (t mod k =? 0) then pos (r-Z.abs t) else 0.
Definition diagonal n t :=
   3*tent 4 (4*n) t - 2*tent 4 (3*n) t + tent 2 (2*n) t - tent 4 (2*n) t.
Definition db t := if m4 t then 3 else 1.
Definition bit (b:bool) : Z := if b then 1 else 0.
Definition reward i j := 3+8*bit (m2 i && m2 j)+8*bit (m4 i && m4 j).

Lemma mod2_eq x y q : x=y+q*2 -> m2 x = m2 y.
Proof. intros ->. unfold m2. now rewrite Z.mod_add by lia. Qed.
Lemma decomp z : z=z mod 4+(z/4)*4.
Proof. pose proof (Z.div_mod z 4 ltac:(lia)). lia. Qed.

Lemma four_even z : m4 z = true -> m2 z = true.
Proof.
  intros H. unfold m4 in H. apply Z.eqb_eq in H.
  change (m2 z = m2 0). apply (mod2_eq _ _ (2*(z/4))).
  pose proof (decomp z). lia.
Qed.

Lemma axis_pos n i : 0<=n -> 0<=axis n i.
Proof. intros H. unfold axis,base,high,pos. destruct (m4 i),(m2 i); lia. Qed.

Lemma diag_pos n t : 0<=n -> 0<=diagonal n t.
Proof.
  intros H. unfold diagonal,tent,pos. fold (m4 t) (m2 t).
  destruct (m4 t) eqn:A.
  - rewrite (four_even _ A). lia.
  - destruct (m2 t); lia.
Qed.

Lemma diag_lower n t : 0<=n -> m2 t = true ->
  2*n*db t - Z.abs t - 2*pos (Z.abs t-3*n) <= diagonal n t.
Proof.
  intros H E. unfold db,diagonal,tent,pos. fold (m4 t) (m2 t).
  rewrite E. destruct (m4 t); lia.
Qed.

Lemma base_cases n i j :
    reward i j <= base i + base j \/
    (m2 (i+j-4*n) = true /\ m2 (i-j) = true /\
     reward i j+1 = base i + base j + db (i+j-4*n) + db (i-j)).
Proof.
  assert (S : m4 (i+j-4*n) = ((i mod 4 + j mod 4) mod 4 =? 0)).
  { unfold m4. rewrite <- Z.add_mod by lia.
    replace (i+j-4*n) with (i+j + (-n)*4) by ring.
    now rewrite Z.mod_add by lia. }
  assert (D : m4 (i-j) = ((i mod 4 - j mod 4) mod 4 =? 0)).
  { unfold m4. now rewrite <- Zminus_mod by lia. }
  assert (E : m2 (i+j-4*n) = ((i mod 4 + j mod 4) mod 2 =? 0)).
  { apply (mod2_eq _ _ (2*(i/4+j/4-n))). pose proof (decomp i). pose proof (decomp j). lia. }
  assert (F : m2 (i-j) = ((i mod 4 - j mod 4) mod 2 =? 0)).
  { apply (mod2_eq _ _ (2*(i/4-j/4))). pose proof (decomp i). pose proof (decomp j). lia. }
  assert (M : forall x, m2 x = (x mod 4 mod 2 =? 0)).
  { intros x. change (m2 x = m2 (x mod 4)). apply (mod2_eq _ _ (2*(x/4))). pose proof (decomp x). lia. }
  unfold reward,base,db. rewrite S,D,E,F,(M i),(M j). unfold m4.
  assert (I : 0<=i mod 4<=3) by (pose proof (Z.mod_pos_bound i 4 ltac:(lia)); lia).
  assert (J : 0<=j mod 4<=3) by (pose proof (Z.mod_pos_bound j 4 ltac:(lia)); lia).
  generalize (i mod 4) (j mod 4) I J.
  intros u v A B.
  assert (Cases : forall z:Z, 0<=z<=3 -> z=0 \/ z=1 \/ z=2 \/ z=3) by lia.
  destruct (Cases u A) as [->|[->|[->| ->]]];
    destruct (Cases v B) as [->|[->|[->| ->]]]; vm_compute; intuition discriminate.
Qed.

Lemma central n x y : 0<=n -> -2*n<=x<=2*n -> -2*n<=y<=2*n ->
    Z.abs (x+y) + Z.abs (x-y) +
    2*(pos (Z.abs (x+y)-3*n) + pos (Z.abs (x-y)-3*n)) <=
    high n x + high n y + 2*n.
Proof.
  intros N X Y. unfold high,pos.
  destruct (Z_le_dec 0 x),(Z_le_dec 0 y),(Z_le_dec 0 (x+y)),(Z_le_dec 0 (x-y)); lia.
Qed.

Theorem pointwise n i j : 0<=n -> 1<=i<=4*n -> 1<=j<=4*n ->
  2*n*reward i j <= axis n i + axis n j + diagonal n (i+j-4*n) + diagonal n (i-j).
Proof.
  intros N I J. unfold axis.
  destruct (base_cases n i j) as [L|[S [D E]]].
  - pose proof (diag_pos _ (i+j-4*n) N). pose proof (diag_pos _ (i-j) N).
    unfold high,pos. nia.
  - pose proof (diag_lower _ _ N S). pose proof (diag_lower _ _ N D).
    pose proof (central n (i-2*n) (j-2*n) N ltac:(lia) ltac:(lia)) as V.
    replace (i-2*n+(j-2*n)) with (i+j-4*n) in V by ring.
    replace (i-2*n-(j-2*n)) with (i-j) in V by ring.
    nia.
Qed.
Print Assumptions pointwise.
