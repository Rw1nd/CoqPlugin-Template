(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_number_of_nodes_node_nonzero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0230a6263015.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_number_of_nodes_node_nonzero :
  forall {A : Type} (l r : btree A), number_of_nodes (node l r) <> 0.
Proof.
  intros A l r H.
  simpl in H.
  discriminate H.
Qed.

End CoqLoad_0230a6263015.
