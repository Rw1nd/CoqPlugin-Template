(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_two
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fdb67aae23ab.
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
Lemma ordered_two :
  forall a b, order a b -> ordered [a; b].
Proof.
  intros a b Hab.
  apply ordered_cons.
  - exact Hab.
  - constructor.
Qed.

End OrderedTheory.
End CoqLoad_fdb67aae23ab.
