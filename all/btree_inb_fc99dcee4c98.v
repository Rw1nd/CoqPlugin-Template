(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_inb_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc99dcee4c98.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Lemma btree_inb_trans :
  forall {A : Type} (t u v : btree A), inb t u -> inb u v -> inb t v.
Proof.
  intros A t u v Htu Huv.
  revert t Htu.
  induction Huv; intros s Hs.
  - exact Hs.
  - apply innodeL.
    apply IHHuv.
    exact Hs.
  - apply innodeR.
    apply IHHuv.
    exact Hs.
Qed.

End CoqLoad_fc99dcee4c98.
