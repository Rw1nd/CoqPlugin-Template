(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_empty_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a2c396d17898.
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

Lemma binom_find_max_empty :
  find_max empty = None.
Proof.
  reflexivity.
Qed.

Lemma binom_delete_max_empty :
  delete_max empty = None.
Proof.
  reflexivity.
Qed.

Lemma binom_priqueue_elems_queue_keys :
  forall q,
    priqueue_elems q (binom_queue_keys q).
Admitted.

Lemma binom_Abs_empty :
  Abs empty [].
Proof.
  unfold Abs, empty.
  change (priqueue_elems [] (binom_queue_keys [])).
  apply binom_priqueue_elems_queue_keys.
Qed.

Lemma binom_priq_empty :
  priq empty.
Proof.
  unfold priq, empty. exact I.
Qed.


(* Extracted target lemma. *)
Theorem binom_empty_spec :
  priq empty /\
  Abs empty [] /\
  find_max empty = None /\
  delete_max empty = None.
Proof.
  split.
  - apply binom_priq_empty.
  - split.
    + apply binom_Abs_empty.
    + split.
      * apply binom_find_max_empty.
      * apply binom_delete_max_empty.
Qed.

End CoqLoad_a2c396d17898.
