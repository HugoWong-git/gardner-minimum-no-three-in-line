(* Centered hyperbola construction. The parameter w represents 3y on the
   modular hyperbola. The signed value lift p w is three times the centered y.
   All physical points use one-based coordinates. *)
From Coq Require Import ZArith Znumtheory Lia List Bool.
Require Import LargeGrid.
Import ListNotations.
Local Open Scope Z_scope.

Definition goodprime (p:Z) := prime p /\ 3 < p.
Definition unit (p u:Z) := 0 < u < p.
Definition label (p u:Z) :=
  if u mod 3 =? 0 then 0 else
  if (p-u) mod 3 =? 0 then -1 else
  if 2*u <? p then 1 else -2.
Definition lift p u := u+p*label p u.
Definition special k := (k =? 1) || (k =? -2).
Definition corner (k l:Z) : point :=
  if special k then (if k =? 1 then 1 else 0, if l =? 1 then 0 else 1)
  else (if k =? -1 then 1 else 0, if l =? 0 then 1 else 0).
Definition keep k l h := negb (Bool.eqb (special k) (special l) && same (corner k l) h).

Definition tile := (point * point)%type.
Definition row (s:tile) := fst (fst s).
Definition mate (s:tile) := snd (fst s).
Definition ix (s:tile) := fst (snd s).
Definition iy (s:tile) := snd (snd s).
Definition X p s := row s + 3*p*ix s.
Definition Y p s := lift p (mate s) + 3*p*iy s.
Definition site p s := (X p s + 1, p + 2*(Y p s / 3)).
Definition valid p t s :=
  unit p (row s) /\ unit p (mate s) /\ (row s*mate s) mod p=t /\
  0<=ix s<=1 /\ 0<=iy s<=1 /\
  keep (label p (row s)) (label p (mate s)) (snd s) = true.

Lemma prime_facts p : goodprime p -> p mod 2 <> 0 /\ p mod 3 <> 0.
Proof.
  intros [P G]. split; intro E; apply Z.mod_divide in E; try lia;
    apply (prime_divisors _ P) in E; lia.
Qed.
Ltac rem_facts a n :=
  let D:=fresh "Div" in let R:=fresh "Rem" in
  pose proof (Z.div_mod a n ltac:(lia)) as D;
  pose proof (Z.mod_pos_bound a n ltac:(lia)) as R.
Lemma label_info p u : goodprime p -> unit p u ->
   -2<=label p u<=1 /\ (3|lift p u) /\
   -3*p < 2*lift p u < 3*p /\
   (special (label p u) = true <-> (p+u) mod 3 = 0).
Proof.
  intros P U. destruct (prime_facts _ P) as [F G].
  unfold goodprime,unit in *. unfold lift,label.
  rem_facts u 3. rem_facts p 3. rem_facts (p-u) 3. rem_facts (p+u) 3. rem_facts p 2.
  destruct (u mod 3 =? 0) eqn:A.
  - apply Z.eqb_eq in A. change (special 0) with false.
    replace (u+p*0) with u by ring. repeat split;try lia;try discriminate.
    + now apply Z.mod_divide.
  - apply Z.eqb_neq in A. destruct ((p-u) mod 3 =? 0) eqn:B.
    + apply Z.eqb_eq in B. change (special (-1)) with false.
      assert (D:(3|u+p*(-1))) by (apply Z.mod_divide;[lia|];rem_facts (u+p*(-1)) 3;lia).
      repeat split;try lia;try discriminate;assumption.
    + apply Z.eqb_neq in B. destruct (2*u <? p) eqn:C.
      * apply Z.ltb_lt in C. change (special 1) with true.
        assert (D:(3|u+p*1)) by (apply Z.mod_divide;[lia|];rem_facts (u+p*1) 3;lia).
        repeat split;try lia;auto.
      * apply Z.ltb_ge in C. change (special (-2)) with true.
        assert (D:(3|u+p*(-2))) by (apply Z.mod_divide;[lia|];rem_facts (u+p*(-2)) 3;lia).
        repeat split;try lia;auto.
Qed.
Lemma label_flip p u : goodprime p -> unit p u ->
    label p (p-u) = -1-label p u.
Proof.
  intros P U. destruct (prime_facts _ P). unfold unit in U.
  rem_facts p 3. rem_facts p 2. rem_facts (p-u) 3. rem_facts u 3.
  unfold label. replace (p-(p-u)) with u by ring.
  destruct ((p-u) mod 3 =? 0) eqn:A;destruct (u mod 3 =? 0) eqn:B;
    try apply Z.eqb_eq in A;try apply Z.eqb_eq in B;try lia.
  destruct (2*(p-u) <? p) eqn:C; destruct (2*u <? p) eqn:D;
  try apply Z.ltb_lt in C;try apply Z.ltb_ge in C;
  try apply Z.ltb_lt in D;try apply Z.ltb_ge in D;lia.
Qed.
Lemma lift_flip p u : goodprime p -> unit p u ->
   lift p (p-u) = -lift p u.
Proof. intros P U. unfold lift. rewrite label_flip by assumption. ring. Qed.

Lemma keep_flip k l i j : -2<=k<=1 -> -2<=l<=1 -> 0<=i<=1 -> 0<=j<=1 ->
   keep k l (i,j) = true -> keep k (-1-l) (i,1-j) = true.
Proof.
  intros K L I J. assert (A:k= -2 \/ k= -1 \/ k=0 \/ k=1) by lia.
  assert (B:l= -2 \/ l= -1 \/ l=0 \/ l=1) by lia.
  assert (C:i=0 \/ i=1) by lia. assert (D:j=0 \/ j=1) by lia.
  destruct A as [->|[->|[->| ->]]];destruct B as [->|[->|[->| ->]]];
  destruct C as [->| ->];destruct D as [->| ->];vm_compute;congruence.
Qed.
Lemma coord_y p t s : goodprime p -> valid p t s ->
    3*(snd (site p s)-p)=2*Y p s.
Proof.
  intros P [_ [U _]]. destruct (label_info _ _ P U) as [_ [[r R] _]].
  assert (D:Y p s mod 3=0).
  { apply Z.mod_divide; [lia|]. exists (r+p*iy s). unfold Y. rewrite R. ring. }
  pose proof (Z.div_mod (Y p s) 3 ltac:(lia)).
  unfold site. cbn [snd]. lia.
Qed.
Lemma strips p t s : goodprime p -> valid p t s ->
    inside (Z.to_nat (4*p)) (site p s) /\
    (fst (site p s)<=p \/ 3*p<fst (site p s)) /\ snd (site p s) mod 2<>0.
Proof.
  intros P V. pose proof (coord_y _ _ _ P V) as E.
  destruct V as [U [W [_ [I [J H]]]]].
  destruct (label_info _ _ P W) as [_ [_ [B _]]]. destruct (prime_facts _ P).
  unfold goodprime,unit in *. unfold inside,site in *. cbn [fst snd] in *.
  unfold X,Y in *. assert (ix s=0 \/ ix s=1) by lia.
  assert (iy s=0 \/ iy s=1) by lia.
  rewrite Z2Nat.id by lia. rem_facts p 2. rem_facts (p + 2 * ((lift p (mate s) + 3 * p * iy s) / 3)) 2. split; [split|split];nia.
Qed.
