(* On a finite square, keep an open site whenever one is encountered.
   Every rejected site stays blocked through subsequent insertions. *)
From Coq Require Import List ZArith Lia Bool.
Require Import LargeGrid Finite.
Import ListNotations.
Local Open Scope Z_scope.

Definition covered (s:list point) p :=
  In p s \/ exists a b, In a s /\ In b s /\ a<>b /\ area a b p=0.
Definition coveredb s p :=
  member p s || existsb (fun a=>existsb
    (fun b=>negb (same a b) && (area a b p =? 0)) s) s.
Lemma covered_ok s p : coveredb s p = true <-> covered s p.
Proof.
  unfold coveredb,covered. rewrite orb_true_iff,member_iff,existsb_exists.
  assert (Diff:forall a b, same a b=false <-> a<>b).
  { intros a b. rewrite <- same_iff. destruct (same a b); intuition discriminate. }
  split.
  - intros [H|[a [A T]]]; [now left|right].
    apply existsb_exists in T as [b [B H]].
    rewrite andb_true_iff,negb_true_iff,Diff,Z.eqb_eq in H. exists a,b. tauto.
  - intros [H|[a [b [A [B [D E]]]]]]; [now left|right].
    exists a. split;[assumption|]. apply existsb_exists. exists b.
    rewrite andb_true_iff,negb_true_iff,Diff,Z.eqb_eq. auto.
Qed.
Lemma stays_covered s t p : incl s t -> covered s p -> covered t p.
Proof.
  intros I [H|[a [b [A [B R]]]]].
  - left. auto.
  - right. exists a,b. auto.
Qed.

Lemma can_add n s p : legal n s -> inside n p -> ~covered s p -> legal n (p::s).
Proof.
  intros [N [I H]] B F.
  assert (X: forall a b, In a s -> In b s -> a<>b -> area a b p<>0).
  { intros a b A C D E. apply F. right. exists a,b. auto. }
  split.
  - constructor; [intro A; apply F;now left|exact N].
  - split; [intros q [<-|Q];auto|].
    intros a b c [A|A] [D|D] [C|C] P Q R; try congruence.
    + subst a. replace (area p b c) with (area b c p) by (unfold area;ring).
      now apply X.
    + subst b. replace (area a p c) with (area c a p) by (unfold area;ring).
      apply X;congruence.
    + subst c. now apply X.
    + now apply H.
Qed.

Lemma fill_list n cells :
  (forall p,In p cells -> inside n p) -> forall s,legal n s ->
    exists t, legal n t /\ incl s t /\ forall p,In p cells -> covered t p.
Proof.
  induction cells as [|p cells IH]; intros B s L.
  - exists s. split; [assumption|]. split; [apply incl_refl|intros x H;contradiction].
  - specialize (IH (fun q Q=>B q (or_intror Q))).
    destruct (coveredb s p) eqn:E.
    + apply covered_ok in E. destruct (IH s L) as [t [T [I A]]].
      exists t. split; [assumption|]. split; [assumption|].
      intros x [<-|H];[now apply (stays_covered s)|auto].
    + assert (F:~covered s p) by (rewrite <-covered_ok;congruence).
      destruct (IH (p::s) (can_add n s p L (B p (or_introl eq_refl)) F)) as [t [T [I A]]].
      exists t. split; [assumption|]. split.
      * intros x H. apply I. now right.
      * intros x [<-|H];[left;apply I;now left|auto].
Qed.

Theorem extend n s : legal n s -> exists t, complete n t /\ incl s t.
Proof.
  intros L. set (board:=list_prod (levels n) (levels n)).
  assert (G:forall p,In p board <-> inside n p).
  { intros [x y]. unfold board, inside. cbn [fst snd]. split.
    - intros P. apply in_prod_iff in P. now rewrite !level_ok in P.
    - intros I. apply in_prod;apply level_ok;tauto. }
  destruct (fill_list n board (fun p H=>proj1 (G p) H) s L) as [t [T [I V]]].
  exists t. split;[split;[assumption|]|assumption].
  intros p B. apply V. now apply G.
Qed.

Definition twice (p:point) : point := (2*fst p,2*snd p).
Lemma twice_injective a b : twice a=twice b -> a=b.
Proof.
  destruct a as [i j],b as [x y]. unfold twice. cbn [fst snd].
  intros H. pose proof (f_equal (@fst Z Z) H) as I.
  pose proof (f_equal (@snd Z Z) H) as J.
  change (2*i=2*x) in I. change (2*j=2*y) in J. f_equal;lia.
Qed.
Lemma nodup_twice s : NoDup s -> NoDup (map twice s).
Proof.
  induction 1 as [|p s P S IH];cbn [map];constructor;[|assumption].
  intros H. apply in_map_iff in H as [u [E I]]. apply twice_injective in E.
  subst u. contradiction.
Qed.
Lemma scale n s : legal n s -> legal (2*n) (map twice s).
Proof.
  intros [D [I A]]. split; [now apply nodup_twice|]. split.
  - intros p H. apply in_map_iff in H as [u [<- U]]. specialize (I u U).
    unfold inside,twice in *. cbn [fst snd]. lia.
  - intros a b c P Q R.
    apply in_map_iff in P as [u [<- U]]. apply in_map_iff in Q as [v [<- V]].
    apply in_map_iff in R as [w [<- W]]. intros D1 D2 D3.
    specialize (A u v w U V W ltac:(congruence) ltac:(congruence) ltac:(congruence)).
    replace (area (twice u) (twice v) (twice w)) with (4*area u v w)
      by (unfold area,twice;cbn [fst snd];ring).
    lia.
Qed.
Print Assumptions extend.
Print Assumptions scale.
