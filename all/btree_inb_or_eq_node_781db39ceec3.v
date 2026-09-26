(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_inb_node_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_781db39ceec3.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_inb_node_inv :
  forall {A : Type} (t l r : btree A), inb t (node l r) -> t = node l r \/ inb t l \/ inb t r.
Proof.
  intros A t l r H.
  inversion H; subst; auto.
Qed.

End CoqLoad_781db39ceec3.
