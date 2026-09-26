(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_feb234adff17.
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
Lemma ordered_app :
  forall l1 l2,
    ordered l1 ->
    ordered l2 ->
    (forall x y, In x l1 -> In y l2 -> order x y) ->
    ordered (l1 ++ l2).
Proof.
  intros l1 l2 H1.
  revert l2.
  induction H1 as [|a|a b l Hab Htail IH]; intros l2 H2 Hcross.
  - simpl.
    exact H2.
  - simpl.
    destruct l2 as [|c l2].
    + constructor.
    + constructor.
      * apply Hcross; simpl; auto.
      * exact H2.
  - simpl.
    constructor.
    + exact Hab.
    + apply IH.
      * exact H2.
      * intros x y Hinx Hiny.
        apply Hcross; simpl; auto.
Qed.

End OrderedTheory.
End CoqLoad_feb234adff17.
