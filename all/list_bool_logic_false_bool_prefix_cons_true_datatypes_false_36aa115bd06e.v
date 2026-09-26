(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: bool_prefix_true_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_36aa115bd06e.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.

Section NoDupHelpers.

Variable X : Type.

End NoDupHelpers.

Section PairListHelpers.

Variable X : Type.

End PairListHelpers.

Definition bool_prefix (c1 c2 : list bool) : Prop :=
  exists s, c2 = c1 ++ s.

Definition strict_bool_prefix (c1 c2 : list bool) : Prop :=
  bool_prefix c1 c2 /\ c1 <> c2.


(* Extracted target lemma. *)
Lemma bool_prefix_true_false :
  forall c1 c2, bool_prefix (true :: c1) (false :: c2) -> False.
Proof.
  intros c1 c2 [s H].
  discriminate H.
Qed.

End CoqLoad_36aa115bd06e.
