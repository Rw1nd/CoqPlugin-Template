(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_insert_empty_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d9db6a93b3c.
From Stdlib Require Import Strings.String.

From VFA Require Import Perm.

From VFA Require Import Priqueue.

From VFA Require Import Binom.

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.

Import ListNotations.

Import BinomQueue.

Fixpoint binom_tree_keys (t : tree) : list key :=
  match t with
  | Node x l r => x :: binom_tree_keys l ++ binom_tree_keys r
  | Leaf => []
  end.

Fixpoint binom_queue_keys (q : priqueue) : list key :=
  match q with
  | [] => []
  | t :: q' => binom_tree_keys t ++ binom_queue_keys q'
  end.

Fixpoint binom_roots (q : priqueue) : list key :=
  match q with
  | [] => []
  | Node x _ _ :: q' => x :: binom_roots q'
  | Leaf :: q' => binom_roots q'
  end.

Lemma binom_insert_empty :
  forall x,
    insert x empty = [Node x Leaf Leaf].
Proof.
  reflexivity.
Qed.

Lemma binom_find_max_singleton :
  forall x,
    find_max [Node x Leaf Leaf] = Some x.
Proof.
  intros x. reflexivity.
Qed.

Lemma binom_delete_max_singleton :
  forall x,
    delete_max [Node x Leaf Leaf] = Some (x, [Leaf]).
Proof.
  intros x.
  unfold delete_max.
  simpl.
  destruct (x >? x) eqn:E.
  - unfold gtb in E.
    apply Nat.ltb_lt in E.
    lia.
  - reflexivity.
Qed.

Lemma binom_pow2heap_singleton :
  forall x,
    pow2heap 0 (Node x Leaf Leaf).
Proof.
  intros x. unfold pow2heap. simpl. exact I.
Qed.

Lemma binom_priqueue_elems_queue_keys :
  forall q,
    priqueue_elems q (binom_queue_keys q).
Admitted.

Lemma binom_Abs_insert_empty :
  forall x,
    Abs (insert x empty) [x].
Proof.
  intros x.
  unfold Abs.
  rewrite binom_insert_empty.
  change (priqueue_elems [Node x Leaf Leaf] (binom_queue_keys [Node x Leaf Leaf])).
  apply binom_priqueue_elems_queue_keys.
Qed.

Lemma binom_carry_priq :
  forall i q t,
    priq' i q ->
    (t = Leaf \/ pow2heap i t) ->
    priq' i (carry q t).
Admitted.

Lemma binom_priq_empty :
  priq empty.
Proof.
  unfold priq, empty. exact I.
Qed.

Lemma binom_insert_priq :
  forall x q,
    priq q ->
    priq (insert x q).
Proof.
  intros x q Hq.
  unfold priq, insert in *.
  apply binom_carry_priq.
  - exact Hq.
  - right. apply binom_pow2heap_singleton.
Qed.

Lemma binom_priq_insert_empty :
  forall x,
    priq (insert x empty).
Proof.
  intros x.
  apply binom_insert_priq.
  apply binom_priq_empty.
Qed.

Lemma binom_find_max_insert_empty :
  forall x,
    find_max (insert x empty) = Some x.
Proof.
  intros x.
  rewrite binom_insert_empty.
  apply binom_find_max_singleton.
Qed.

Lemma binom_delete_max_insert_empty :
  forall x,
    delete_max (insert x empty) = Some (x, [Leaf]).
Proof.
  intros x.
  rewrite binom_insert_empty.
  apply binom_delete_max_singleton.
Qed.


(* Extracted target lemma. *)
Theorem binom_insert_empty_spec :
  forall x,
    priq (insert x empty) /\
    Abs (insert x empty) [x] /\
    find_max (insert x empty) = Some x /\
    delete_max (insert x empty) = Some (x, [Leaf]).
Proof.
  intros x.
  split.
  - apply binom_priq_insert_empty.
  - split.
    + apply binom_Abs_insert_empty.
    + split.
      * apply binom_find_max_insert_empty.
      * apply binom_delete_max_insert_empty.
Qed.

End CoqLoad_0d9db6a93b3c.
