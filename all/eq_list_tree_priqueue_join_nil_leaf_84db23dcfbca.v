(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_join_nil_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84db23dcfbca.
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

Lemma binom_carry_leaf_id :
  forall q,
    carry q Leaf = q.
Proof.
  intros q.
  destruct q as [|t q']; simpl.
  - reflexivity.
  - destruct t; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma binom_join_nil_l :
  forall q,
    join [] q Leaf = q.
Proof.
  intros q.
  unfold join.
  simpl.
  apply binom_carry_leaf_id.
Qed.

End CoqLoad_84db23dcfbca.
