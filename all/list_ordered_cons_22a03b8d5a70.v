(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_22a03b8d5a70.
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

Lemma ordered_inv :
  forall a b l,
    ordered (a :: b :: l) ->
    order a b /\ ordered (b :: l).
Proof.
  intros a b l H.
  inversion H; subst.
  auto.
Qed.


(* Extracted target lemma. *)
Lemma ordered_tail :
  forall a l,
    ordered (a :: l) ->
    ordered l.
Proof.
  intros a l H.
  destruct l as [|b l'].
  - constructor.
  - exact (proj2 (ordered_inv a b l' H)).
Qed.

End OrderedTheory.
End CoqLoad_22a03b8d5a70.
