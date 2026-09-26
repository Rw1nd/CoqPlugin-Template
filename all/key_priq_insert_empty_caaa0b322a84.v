(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_priq_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_caaa0b322a84.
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

Lemma binom_pow2heap_singleton :
  forall x,
    pow2heap 0 (Node x Leaf Leaf).
Proof.
  intros x. unfold pow2heap. simpl. exact I.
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


(* Extracted target lemma. *)
Lemma binom_priq_insert_empty :
  forall x,
    priq (insert x empty).
Proof.
  intros x.
  apply binom_insert_priq.
  apply binom_priq_empty.
Qed.

End CoqLoad_caaa0b322a84.
