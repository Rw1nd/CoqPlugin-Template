(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_inb_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_946e65e2721c.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Theorem btree_inb_decidable :
  forall {A : Type} (eq_dec : forall a b : A, {a = b} + {a <> b}),
    forall a p : btree A, {inb a p} + {~ inb a p}.
Proof.
  intros A eq_dec a p.
  exact (inb_dec A eq_dec a p).
Qed.

End CoqLoad_946e65e2721c.
