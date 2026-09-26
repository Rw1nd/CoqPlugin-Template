(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: bool_prefix_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d95b42bd7e6e.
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
Lemma bool_prefix_refl :
  forall c : list bool, bool_prefix c c.
Proof.
  intro c.
  exists [].
  rewrite app_nil_r.
  reflexivity.
Qed.

End CoqLoad_d95b42bd7e6e.
