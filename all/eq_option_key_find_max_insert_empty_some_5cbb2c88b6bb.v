(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_find_max_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5cbb2c88b6bb.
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


(* Extracted target lemma. *)
Lemma binom_find_max_insert_empty :
  forall x,
    find_max (insert x empty) = Some x.
Proof.
  intros x.
  rewrite binom_insert_empty.
  apply binom_find_max_singleton.
Qed.

End CoqLoad_5cbb2c88b6bb.
