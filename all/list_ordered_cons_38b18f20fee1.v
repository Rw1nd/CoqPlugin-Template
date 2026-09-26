(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_cons_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38b18f20fee1.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib.

From Coq Require Import Lists.List.

Import ListNotations.

Section OrderedTheory.

Variable A : Type.

Variable order : A -> A -> Prop.

Inductive ordered : list A -> Prop :=
  | ordered_nil : ordered []
  | ordered_one : forall a : A, ordered (a :: [])
  | ordered_cons :
      forall (a b : A) (l : list A),
        order a b -> ordered (b :: l) -> ordered (a :: b :: l).


(* Extracted target lemma. *)
Lemma ordered_cons_intro :
  forall a b l, order a b -> ordered (b :: l) -> ordered (a :: b :: l).
Proof.
  intros a b l Hab Hord.
  exact (ordered_cons a b l Hab Hord).
Qed.

End OrderedTheory.
End CoqLoad_38b18f20fee1.
