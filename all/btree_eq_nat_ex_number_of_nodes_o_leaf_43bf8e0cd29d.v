(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_number_of_nodes_zero_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_43bf8e0cd29d.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_number_of_nodes_zero_inv :
  forall {A : Type} (t : btree A), number_of_nodes t = 0 -> exists a, t = leaf a.
Proof.
  destruct t as [a | l r]; simpl; intro H.
  - exists a. reflexivity.
  - discriminate H.
Qed.

End CoqLoad_43bf8e0cd29d.
