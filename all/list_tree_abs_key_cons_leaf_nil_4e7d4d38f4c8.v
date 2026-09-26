(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Abs_leaf_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e7d4d38f4c8.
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

Lemma binom_priqueue_elems_queue_keys :
  forall q,
    priqueue_elems q (binom_queue_keys q).
Admitted.


(* Extracted target lemma. *)
Lemma binom_Abs_leaf_nil :
  Abs [Leaf] [].
Proof.
  unfold Abs.
  change (priqueue_elems [Leaf] (binom_queue_keys [Leaf])).
  apply binom_priqueue_elems_queue_keys.
Qed.

End CoqLoad_4e7d4d38f4c8.
