(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_pbright_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_235b02a1535c.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.


(* Extracted target lemma. *)
Lemma inpb_pbright_inv :
  forall t b : pbtree A, inpb t (pbright b) -> t = pbright b \/ inpb t b.
Proof.
  intros t b H.
  inversion H; subst; eauto.
Qed.

End PBTreeFacts.
End CoqLoad_235b02a1535c.
