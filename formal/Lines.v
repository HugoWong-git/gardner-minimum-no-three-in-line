(* In a legal set, two different blocking pairs for the same site
   cannot share an endpoint. This is the geometric step in the first proof. *)
From Coq Require Import List Arith Bool Lia ZArith Sorting.Permutation.
Require Import Grid Counting Paths Bounds Reduction Symmetry.
Import ListNotations.
Local Opaque hit grid.

Lemma edge_turn p a b : edge p a b = true -> edge p b a = true.
Proof. rewrite !edge_spec. unfold area. intros [A [B [C D]]]. repeat split; try congruence; nia. Qed.

Lemma same_line p a b c : p <> a ->
  area p a b = 0%Z -> area p a c = 0%Z -> area a b c = 0%Z.
Proof.
  intros N B C.
  assert (M : forall z:nat->Z, z=X \/ z=Y ->
         ((z p-z a)*area a b c = (z b-z a)*area a p c - (z c-z a)*area a p b)%Z).
  { intros z [-> | ->]; unfold area; ring. }
  assert (D : area a p c = 0%Z) by (unfold area in *; nia).
  assert (E : area a p b = 0%Z) by (unfold area in *; nia).
  pose proof (M X (or_introl eq_refl)) as U.
  pose proof (M Y (or_intror eq_refl)) as V.
  rewrite D,E,!Z.mul_0_r,Z.sub_diag in U,V.
  destruct (Z.eq_dec (area a b c) 0) as [H|H]; [assumption|].
  exfalso. apply N. apply coords_injective; nia.
Qed.

Lemma same_partner s p a b c :
  legal s -> In a s -> In b s -> In c s ->
  edge p a b = true -> edge p a c = true -> b=c.
Proof.
  intros [D [I L]] A B C E F. apply edge_spec in E,F.
  destruct E as [Ab [Pa [Pb G]]]. destruct F as [Ac [_ [Pc H]]].
  destruct (Nat.eq_dec b c); [assumption|].
  assert (T : hit s a = true).
  { apply hit_spec. exists b,c. split; [assumption|]. split; [assumption|].
    apply edge_spec. repeat split; [assumption|assumption|assumption|].
    now apply (same_line p). }
  rewrite (L a A) in T. discriminate.
Qed.

Definition only_pair s p a b :=
  In a s /\ In b s /\ edge p a b = true /\
  forall c d, In c s -> In d s -> edge p c d = true ->
                (a=c /\ b=d) \/ (a=d /\ b=c).
Definition unique_pair s p := exists a b, only_pair s p a b.

Lemma forced_pair s p i :
  legal s -> hit s p = true -> hit (drop i s) p = false ->
  exists b, only_pair s p i b.
Proof.
  intros L H N.
  assert (Use : forall a b, In a s -> In b s -> edge p a b = true ->
                        a=i \/ b=i).
  { intros a b A B E. destruct (Nat.eq_dec a i); [auto|].
    destruct (Nat.eq_dec b i); [auto|].
    assert (hit (drop i s) p = true).
    { apply hit_spec. exists a,b. split; [now apply in_in_remove|].
      split; [now apply in_in_remove|assumption]. }
    congruence. }
  assert (Have : exists b, In i s /\ In b s /\ edge p i b = true).
  { apply hit_spec in H as [a [b [A [B E]]]].
    destruct (Use a b A B E) as [-> | ->]; [exists b;auto |].
    exists a. split; [assumption|]. split; [assumption|now apply edge_turn]. }
  destruct Have as [b [I [B E]]]. exists b. split; [assumption|].
  split; [assumption|]. split; [assumption|]. intros c d C D F.
  destruct (Use c d C D F) as [-> | ->].
  - left. split; [reflexivity|]. now apply (same_partner s p i).
  - right. split; [reflexivity|]. apply (same_partner s p i); try assumption.
    now apply edge_turn.
Qed.

Lemma only_loss s p a b :
  only_pair s p a b ->
  forall i, loss s i p = (bit (a =? i) + bit (b =? i)).
Proof.
  intros [A [B [E U]]] i.
  assert (H : hit s p = true) by (apply hit_spec; exists a,b;auto).
  assert (D : a<>b) by (apply edge_spec in E; tauto).
  assert (F : a=i \/ b=i -> hit (drop i s) p = false).
  { intros V. destruct (hit (drop i s) p) eqn:K; [|reflexivity].
    apply hit_spec in K as [u [v [M [N L]]]].
    apply in_remove in M as [M R]. apply in_remove in N as [N T].
    specialize (U u v M N L). destruct V; destruct U as [[? ?]|[? ?]]; congruence. }
  unfold loss. rewrite H.
  destruct (a =? i) eqn:Ai, (b =? i) eqn:Bi.
  - apply Nat.eqb_eq in Ai,Bi. congruence.
  - apply Nat.eqb_eq in Ai. rewrite F; [reflexivity|auto].
  - apply Nat.eqb_eq in Bi. rewrite F; [reflexivity|auto].
  - apply Nat.eqb_neq in Ai,Bi.
    assert (hit (drop i s) p = true).
    { apply hit_spec. exists a,b. split; [now apply in_in_remove|].
      split; [now apply in_in_remove|assumption]. }
    now rewrite H0.
Qed.

Lemma count_once s p :
    NoDup s -> In p s -> total s (fun i => bit (p =? i)) = 1.
Proof.
  intros Nd I. apply in_split in I as [u [v E]]. subst s.
  pose proof (Permutation_sym (Permutation_middle u v p)) as P.
  apply (Permutation_NoDup P) in Nd. apply NoDup_cons_iff in Nd as [N _].
  rewrite (total_permutation _ _ _ P). cbn [total]. rewrite Nat.eqb_refl.
  assert (Z : total (u++v) (fun i => bit (p =? i)) =
              total (u++v) (fun _ => 0)).
  { apply total_ext. intros i H. destruct (p =? i) eqn:J; [|reflexivity].
    apply Nat.eqb_eq in J. congruence. }
  rewrite Z,total_const,Nat.mul_0_r. reflexivity.
Qed.

Definition degree s p := total s (fun i => loss s i p).
Definition once s p := (degree s p =? 2).
Definition e s := total grid (fun p => bit (once s p)).

Lemma unique_degree s p :
  NoDup s -> unique_pair s p -> degree s p = 2.
Proof.
  intros D [a [b H]]. unfold degree.
  pose proof (only_loss _ _ _ _ H) as L.
  destruct H as [A [B _]].
  transitivity (total s (fun i => bit (a=?i) + bit (b=?i))).
  - apply total_ext. auto.
  - rewrite total_plus, (count_once _ _ D A), (count_once _ _ D B). reflexivity.
Qed.

Lemma degree_cases s p : legal s ->
  degree s p = 0 \/ (degree s p = 2 /\ unique_pair s p).
Proof.
  intros L. destruct (existsb (fun i => negb (hit (drop i s) p)) s) eqn:E,
    (hit s p) eqn:H.
  - apply existsb_exists in E as [i [I E]]. apply negb_true_iff in E.
    destruct (forced_pair s p i L H E) as [b B].
    assert (U : unique_pair s p) by (exists i,b;assumption).
    right. split; [apply unique_degree; [exact (proj1 L)|assumption]|assumption].
  - left. unfold degree. transitivity (total s (fun _ => 0)).
    + apply total_ext. intros i _. unfold loss. rewrite H. reflexivity.
    + rewrite total_const. lia.
  - left. unfold degree. transitivity (total s (fun _ => 0)).
    + apply total_ext. intros i I. unfold loss. rewrite H.
      destruct (hit (drop i s) p) eqn:F; [reflexivity|].
      assert (existsb (fun j => negb (hit (drop j s) p)) s = true).
      { apply existsb_exists. exists i. split; [assumption|now rewrite F]. }
      congruence.
    + rewrite total_const. lia.
  - left. unfold degree. transitivity (total s (fun _ => 0)).
    + apply total_ext. intros i _. unfold loss. rewrite H. reflexivity.
    + rewrite total_const. lia.
Qed.

Theorem once_spec s p : legal s -> (once s p = true <-> unique_pair s p).
Proof.
  intros L. unfold once. rewrite Nat.eqb_eq. split.
  - intros H. destruct (degree_cases _ p L); [lia | tauto].
  - apply unique_degree. exact (proj1 L).
Qed.

Theorem deletion_identity s : legal s -> mass s s = 2*e s.
Proof.
  intros L. rewrite mass_sites. unfold e.
  replace (2*total grid (fun p => bit (once s p))) with
      (total grid (fun p => bit (once s p)) + total grid (fun p => bit (once s p)))
       by lia.
  rewrite <- total_plus. apply total_ext. intros p _.
  change (degree s p = bit (degree s p =? 2) + bit (degree s p =? 2)).
  destruct (degree_cases _ p L) as [-> | [-> _]]; reflexivity.
Qed.
Print Assumptions deletion_identity.
