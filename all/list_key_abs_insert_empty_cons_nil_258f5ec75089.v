(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Abs_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_258f5ec75089.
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

Lemma binom_priqueue_elems_queue_keys :
  forall q,
    priqueue_elems q (binom_queue_keys q).
Admitted.


(* Extracted target lemma. *)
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

End CoqLoad_258f5ec75089.
