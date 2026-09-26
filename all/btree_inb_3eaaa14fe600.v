(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_inb_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3eaaa14fe600.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_inb_refl : forall {A : Type} (t : btree A), inb t t.
Proof.
  intro t.
  apply inleaf.
Qed.

End CoqLoad_3eaaa14fe600.
