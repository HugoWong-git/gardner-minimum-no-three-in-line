(* A short proof of an extremal coverage bound and its equality case.
   "room s" contains the selected dots and every remaining legal move. *)
From Coq Require Import List Arith Bool Lia Sorting.Permutation.
Require Import Grid Counting Paths Symmetry Lines Updates.
Import ListNotations.
Local Opaque hit edge.

Definition room (s:list nat) := filter (fun p => negb (hit s p)) grid.
Lemma room_spec s p : In p (room s) <-> In p grid /\ hit s p = false.
Proof. unfold room. rewrite filter_In, negb_true_iff. tauto. Qed.
Lemma room_size s : length (room s) + h s = board_size.
Proof.
  assert (C : forall ps, length (filter (fun p => negb (hit s p)) ps)
               + total ps (fun p => bit (hit s p)) = length ps).
  { induction ps as [|p ps IH]; [reflexivity|].
    cbn [filter total]. destruct (hit s p); cbn [length negb bit];lia. }
  unfold room,h. rewrite C. unfold grid. now rewrite length_seq.
Qed.

Local Opaque grid h.
Lemma room_contains s t : legal t -> incl s t -> incl t (room s).
Proof.
  intros [_ [I H]] A p P. apply room_spec. split; [auto|].
  destruct (hit s p) eqn:E; [|reflexivity].
  apply (hit_mono _ _ _ A) in E. now rewrite (H _ P) in E.
Qed.

Lemma open_move s x :
  legal s -> In x (room s) -> ~ In x s -> legal (x::s).
Proof.
  intros [D [I L]] X R. apply room_spec in X as [P H]. split.
  - now constructor.
  - split; [now apply incl_cons|].
    intros p K. rewrite hit_update. apply orb_false_iff. split.
    + destruct K as [<-|K];auto.
    + unfold ray. destruct (existsb (edge p x) s) eqn:E;[|reflexivity].
      apply existsb_exists in E as [q [Q F]]. apply edge_spec in F.
      destruct K as [<-|K]; [tauto|].
      assert (W : hit s x = true).
      { apply hit_spec. exists p,q. split; [assumption|]. split; [assumption|].
        apply edge_spec. destruct F as [U [V [W T]]]. repeat split; try congruence.
        unfold area in *. nia. }
      congruence.
Qed.

Lemma done_or_open s : legal s ->
  complete s \/ exists x, In x (room s) /\ ~ In x s.
Proof.
  intro L.
  assert (M : forall xs, incl xs s \/ exists x, In x xs /\ ~ In x s).
  { induction xs as [|x xs IH].
    - left. intros i I. inversion I.
    - destruct (in_dec Nat.eq_dec x s) as [H|H].
      + destruct IH as [I|[y [J K]]].
        * left. now apply incl_cons.
        * right. exists y. split;[now right|assumption].
      + right. exists x. split;[now left|assumption]. }
  destruct (M (room s)) as [I|I]; [left|now right]. split; [assumption|].
  intros p P. destruct (hit s p) eqn:E; [now right|].
  left. apply I,room_spec;auto.
Qed.

Theorem extend_to_complete s :
  legal s -> exists t, incl s t /\ complete t.
Proof.
  assert (A : forall fuel u, legal u -> length grid <= length u + fuel ->
            exists t, incl u t /\ complete t).
  { induction fuel as [|fuel IH]; intros u L Bound;
      destruct (done_or_open _ L) as [C|[x [X D]]];
      try (exists u; split; [apply incl_refl|assumption]).
    - pose proof (open_move _ _ L X D) as [N [I _]].
      pose proof (NoDup_incl_length N I). cbn [length] in *. lia.
    - destruct (IH (x::u) (open_move _ _ L X D) ltac:(cbn [length];lia)) as [t [I F]].
      exists t. split; [|assumption]. intros p P. apply I. now right. }
  intro L. apply (A (length grid)); [assumption|lia].
Qed.

Theorem coverage_bound m s :
  (forall u, complete u -> m <= length u) ->
  legal s -> h s + m <= board_size.
Proof.
  intros Min L. destruct (extend_to_complete _ L) as [t [I H]].
  pose proof (complete_count _ H). pose proof (h_le _ _ I). specialize (Min _ H). lia.
Qed.

Theorem unique_completion m s :
  (forall u, complete u -> m <= length u) -> legal s ->
  h s + m = board_size ->
  forall t, incl s t -> complete t -> Permutation t (room s).
Proof.
  intros Min L Bound t I H.
  pose proof (room_contains _ _ (proj1 H) I) as Sub.
  pose proof (Min _ H). pose proof (room_size s).
  apply NoDup_Permutation; [exact (proj1 (proj1 H))| |].
  - apply NoDup_filter,grid_nodup.
  - assert (J : incl (room s) t).
    { apply NoDup_length_incl; [exact (proj1 (proj1 H))|lia|assumption]. }
    intro p. split;auto.
Qed.
Print Assumptions extend_to_complete.
Print Assumptions coverage_bound.
Print Assumptions unique_completion.
