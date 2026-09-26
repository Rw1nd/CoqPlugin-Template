(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: btree_distinct_leaves_decidable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8079a197b4df.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.


(* Extracted target lemma. *)
Theorem btree_distinct_leaves_decidable :
  forall {A : Type} (eq_dec : forall a b : A, {a = b} + {a <> b})
         (t : btree A), {distinct_leaves t} + {~ distinct_leaves t}.
Proof.
  intros A eq_dec t.
  exact (distinct_leaves_dec A eq_dec t).
Qed.

End CoqLoad_8079a197b4df.
