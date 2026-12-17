(* Finite sums with integer weights. *)
From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint total {A:Type} (l:list A) (w:A->Z) : Z :=
  match l with [] => 0 | p::s => w p + total s w end.
Lemma sum_add {A} (l:list A) f g :
  total l (fun i=>f i+g i) = total l f + total l g.
Proof. induction l; cbn [total]; lia. Qed.
Lemma sum_sub {A} (l:list A) f g :
  total l (fun i=>f i-g i) = total l f - total l g.
Proof. induction l; cbn [total]; lia. Qed.
Lemma sum_mul {A} (l:list A) z f :
  total l (fun i=>z*f i) = z*total l f.
Proof. induction l; cbn [total]; nia. Qed.
Lemma sum_const {A} (l:list A) z :
  total l (fun _=>z) = z*Z.of_nat (length l).
Proof. induction l; cbn [total length]; [lia|rewrite Nat2Z.inj_succ; nia]. Qed.
Lemma sum_app {A} (l r:list A) f :
  total (l++r) f = total l f + total r f.
Proof. induction l; cbn [total app]; lia. Qed.
Lemma sum_map {A B} (l:list A) (f:A->B) g :
  total (map f l) g = total l (fun i=>g (f i)).
Proof. induction l; cbn [total map]; lia. Qed.
Lemma sum_swap {A B} (l:list A) (r:list B) (f:A->B->Z) :
  total l (fun i=>total r (f i)) = total r (fun j=>total l (fun i=>f i j)).
Proof.
  induction l; cbn [total].
  - rewrite sum_const. lia.
  - rewrite sum_add. lia.
Qed.
Lemma sum_le {A} (l:list A) f g : (forall i, In i l -> f i<=g i) ->
  total l f <= total l g.
Proof.
  induction l as [|i s IH]; intros H; cbn [total]; [lia|].
  apply Z.add_le_mono; [apply H;now left|]. apply IH. intros p P. apply H. now right.
Qed.
Lemma sum_ext {A} (l:list A) f g : (forall i, In i l -> f i=g i) ->
  total l f = total l g.
Proof.
  intros E. apply Z.le_antisymm;apply sum_le;intros p P;rewrite (E _ P); lia.
Qed.
Lemma sum_pos {A} (l:list A) f : (forall i, In i l -> 0<=f i) -> 0<=total l f.
Proof.
  intros P. pose proof (sum_le l (fun _=>0) f P) as X. rewrite sum_const in X. lia.
Qed.
Lemma sum_at {A} (l:list A) f x : In x l -> (forall i, In i l -> 0<=f i) ->
  f x<=total l f.
Proof.
  induction l as [|j l IH]; intros H P; [contradiction|]. cbn [total].
  assert (R: forall i, In i l -> 0<=f i) by (intros i I;apply P;now right).
  specialize (P j (or_introl eq_refl)). destruct H as [->|H].
  - pose proof (sum_pos _ _ R). lia.
  - specialize (IH H R). lia.
Qed.

Definition levels k := map Z.of_nat (seq 1 k).
Lemma level_ok k x : In x (levels k) <-> 1<=x<=Z.of_nat k.
Proof.
  unfold levels. rewrite in_map_iff. split.
  - intros [y [<- H]]. apply in_seq in H. lia.
  - intros H. exists (Z.to_nat x). rewrite in_seq. lia.
Qed.
Lemma levels_len k : length (levels k) = k.
Proof. unfold levels. now rewrite length_map,length_seq. Qed.
Lemma levels_next k : levels (S k) = levels k ++ [Z.of_nat (S k)].
Proof.
  unfold levels. rewrite seq_S,map_app. cbn [map]. reflexivity.
Qed.
Lemma sum_next k w : total (levels (S k)) w = total (levels k) w + w (Z.of_nat (S k)).
Proof. rewrite levels_next,sum_app. cbn [total]. lia. Qed.
Lemma triangular k : 2*total (levels k) (fun i=>i) = Z.of_nat k*(Z.of_nat k+1).
Proof.
  induction k; [reflexivity|]. rewrite sum_next,Nat2Z.inj_succ. nia.
Qed.

Definition span k := 0::(levels k ++ map Z.opp (levels k)).
Lemma span_ok k x : -Z.of_nat k<=x<=Z.of_nat k -> In x (span k).
Proof.
  intros H. unfold span. destruct (Z.eq_dec x 0) as [->|E]; [now left|].
  right. apply in_or_app. destruct (Z_le_dec 0 x).
  - left. apply level_ok. lia.
  - right. apply in_map_iff. exists (-x). rewrite level_ok. lia.
Qed.
Lemma span_even k f : (forall x, f (-x)= f x) ->
  total (span k) f = f 0+2*total (levels k) f.
Proof.
  intros E. unfold span. cbn [total]. rewrite sum_app,sum_map.
  assert (L : total (levels k) (fun i=> f (-i)) = total (levels k) f).
  { apply sum_ext. intros x _. apply E. }
  rewrite L. lia.
Qed.
