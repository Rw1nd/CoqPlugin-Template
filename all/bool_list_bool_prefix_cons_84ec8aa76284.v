(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: bool_prefix_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84ec8aa76284.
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
Lemma bool_prefix_cons_inv :
  forall b c1 c2,
    bool_prefix (b :: c1) (b :: c2) ->
    bool_prefix c1 c2.
Proof.
  intros b c1 c2 [s H].
  exists s.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_84ec8aa76284.
