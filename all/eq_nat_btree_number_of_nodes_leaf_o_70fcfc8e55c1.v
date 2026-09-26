(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_number_of_nodes_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70fcfc8e55c1.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_number_of_nodes_leaf :
  forall {A : Type} (a : A), number_of_nodes (leaf a) = 0.
Proof.
  reflexivity.
Qed.

End CoqLoad_70fcfc8e55c1.
