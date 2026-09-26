(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d5bbe61a989b.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Theorem btree_decidable :
  forall {A : Type} (eq_dec : forall a b : A, {a = b} + {a <> b}),
    forall a b : btree A, {a = b} + {a <> b}.
Proof.
  intros A eq_dec a b.
  exact (btree_dec A eq_dec a b).
Qed.

End CoqLoad_d5bbe61a989b.
