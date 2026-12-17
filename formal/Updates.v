(* Relations between the geometric definitions and the two search states. *)
From Coq Require Import List Arith Bool Lia.
Require Import Grid Counting Paths Bounds Lines.
Import ListNotations.
Local Opaque hit grid edge once.

Definition ray s x p := existsb (edge p x) s.

Lemma hit_update s x p : hit (x::s) p = (hit s p || ray s x p).
Proof.
  apply eq_true_iff_eq. unfold ray.
  rewrite orb_true_iff, !hit_spec, existsb_exists. split.
  - intros [a [b [[A|A] [[B|B] E]]]].
    + subst a b. apply edge_spec in E. tauto.
    + subst a. right. exists b. auto.
    + subst b. right. exists a. split; [assumption|now apply edge_turn].
    + left. exists a,b. auto.
  - intros [[a [b [A [B E]]]] | [b [B E]]].
    + exists a,b. split; [now right|]. split; [now right|auto].
    + exists x,b. split; [now left|]. split; [now right|auto].
Qed.

Lemma ray_absent s x p : ray s x p = false ->
   forall b, In b (x::s) -> edge p x b = true -> False.
Proof.
  intros N b [B|B] E.
  - subst b. apply edge_spec in E. tauto.
  - assert (ray s x p = true).
    { unfold ray. apply existsb_exists. exists b. auto. }
    congruence.
Qed.

Lemma unchanged s x p :
  ray s x p = false -> (unique_pair (x::s) p <-> unique_pair s p).
Proof.
  intros N. pose proof (ray_absent s x p N) as F.
  assert (Old : forall a b, In a (x::s) -> In b (x::s) ->
                   edge p a b = true -> In a s /\ In b s).
  { intros a b A B E. destruct A as [-> |A].
    - exfalso. now apply (F b).
    - destruct B as [-> |B]; [|auto]. exfalso.
      apply (F a); [now right|now apply edge_turn]. }
  split; intros [a [b [A [B [E U]]]]]; exists a,b.
  - destruct (Old _ _ A B E) as [A' B'].
    unfold only_pair. repeat (split; [assumption|]).
    intros c d C D T. apply U; [now right|now right|assumption].
  - unfold only_pair. split; [now right|]. split; [now right|].
    split; [assumption|]. intros c d C D T.
    destruct (Old _ _ C D T). now apply U.
Qed.

Theorem single_update s x p : legal s -> ~ In x s -> legal (x::s) ->
  once (x::s) p =
    ((once s p && negb (ray s x p)) || (ray s x p && negb (hit s p))).
Proof.
  intros L N A. destruct (ray s x p) eqn:R.
  - destruct (hit s p) eqn:H.
    + rewrite andb_false_r. cbn. destruct (once (x::s) p) eqn:E; [|reflexivity].
      apply (once_spec _ _ A) in E as [a [b [I [J [K U]]]]].
      unfold ray in R. apply existsb_exists in R as [y [Y T]].
      specialize (U x y (or_introl eq_refl) (or_intror Y) T) as V.
      apply hit_spec in H as [c [d [C [D W]]]].
      specialize (U c d (or_intror C) (or_intror D) W).
      destruct V as [[V V']|[V V']], U as [[U U']|[U U']]; congruence.
    + rewrite andb_false_r. cbn. apply (once_spec _ _ A).
      destruct (forced_pair (x::s) p x A) as [b B].
      * rewrite hit_update,R. now rewrite orb_true_r.
      * now rewrite drop_cons.
      * exists x,b. exact B.
  - cbn. rewrite andb_true_r, orb_false_r. apply eq_true_iff_eq.
    rewrite (once_spec _ _ A), (once_spec _ _ L). now apply unchanged.
Qed.

Lemma ray_loss s i p : legal s -> In i s ->
   loss s i p = bit (once s p && ray s i p).
Proof.
  intros L I.
  destruct (loss s i p =? 1) eqn:Z.
  - apply Nat.eqb_eq in Z. rewrite Z.
    assert (V : hit s p = true /\ hit (drop i s) p = false).
    { unfold loss,bit in Z. destruct (hit s p), (hit (drop i s) p); intuition discriminate. }
    destruct (forced_pair _ _ _ L (proj1 V) (proj2 V)) as [b B].
    assert (W : once s p = true).
    { apply (once_spec _ _ L). exists i,b. assumption. }
    assert (R : ray s i p = true).
    { unfold ray. apply existsb_exists. exists b. unfold only_pair in B. tauto. }
    now rewrite W,R.
  - apply Nat.eqb_neq in Z.
    assert (Q : loss s i p = 0).
    { unfold loss,bit in *. destruct (hit s p), (hit (drop i s) p); lia. }
    rewrite Q. destruct (once s p && ray s i p) eqn:E; [|reflexivity].
    apply andb_true_iff in E as [U V]. apply (once_spec _ _ L) in U as [a [b T]].
    unfold ray in V. apply existsb_exists in V as [j [J R]].
    pose proof (only_loss _ _ _ _ T i) as K.
    destruct T as [_ [_ [G F]]]. apply edge_spec in G as [D _].
    destruct (F i j I J R) as [[E1 E2]|[E1 E2]]; subst a b.
    + assert (A : (j =? i) = false) by (apply Nat.eqb_neq;congruence).
      rewrite A,Nat.eqb_refl in K. exfalso. apply Z. exact K.
    + assert (A : (j =? i) = false) by (apply Nat.eqb_neq;congruence).
      rewrite A,Nat.eqb_refl in K. exfalso. apply Z. exact K.
Qed.

Theorem ray_cost s i : legal s -> In i s ->
  cost s i = total grid (fun p => bit (once s p && ray s i p)).
Proof.
  intros L I. rewrite cost_loss. apply total_ext. intros p _.
  now apply ray_loss.
Qed.

(* For the alternate state, deleting i undoes exactly the new line
   through i while retaining all other new lines. *)
Lemma ray_drop s x i p : legal (x::s) -> In i s ->
  ray (drop i s) x p = (ray s x p && negb (edge p x i)).
Proof.
  intros L I. apply eq_true_iff_eq. unfold ray.
  rewrite andb_true_iff, negb_true_iff, !existsb_exists. split.
  - intros [b [B E]]. apply in_remove in B as [B D].
    split; [exists b;auto|]. destruct (edge p x i) eqn:T; [|reflexivity].
    exfalso. apply D. apply (same_partner (x::s) p x b i L);
      [now left|now right|now right|assumption|assumption].
  - intros [[b [B E]] T]. exists b. split; [|assumption].
    apply in_in_remove; [congruence|assumption].
Qed.

Theorem without_update s x i p : ~ In x s -> legal (x::s) -> In i s ->
    hit (drop i (x::s)) p = (hit (drop i s) p || (ray s x p && negb (edge p x i))).
Proof.
  intros N L I.
  assert (D : drop i (x::s) = x::drop i s).
  { unfold drop. cbn [remove]. destruct (Nat.eq_dec i x); congruence. }
  rewrite D,hit_update. now rewrite ray_drop.
Qed.
Print Assumptions single_update.
Print Assumptions ray_cost.
Print Assumptions without_update.
