(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_number_of_nodes_zero_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a43c50bd05e5.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.

Lemma btree_number_of_nodes_zero_inv :
  forall {A : Type} (t : btree A), number_of_nodes t = 0 -> exists a, t = leaf a.
Proof.
  destruct t as [a | l r]; simpl; intro H.
  - exists a. reflexivity.
  - discriminate H.
Qed.


(* Extracted target lemma. *)
Lemma btree_number_of_nodes_zero_iff :
  forall {A : Type} (t : btree A), number_of_nodes t = 0 <-> exists a, t = leaf a.
Proof.
  split.
  - apply btree_number_of_nodes_zero_inv.
  - intros [a Ha].
    subst t.
    reflexivity.
Qed.

End CoqLoad_a43c50bd05e5.
