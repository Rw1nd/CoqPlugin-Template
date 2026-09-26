(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_inb_leaf_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33d98c8a1416.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_inb_leaf_inv :
  forall {A : Type} (t : btree A) (a : A), inb t (leaf a) -> t = leaf a.
Proof.
  intros A t a H.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_33d98c8a1416.
