(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f91e8cf79fe.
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

Section OrderedTransitivity.

Hypothesis order_trans :
  forall a b c : A, order a b -> order b c -> order a c.

End OrderedTransitivity.

Section OrderedIrrefl.

Hypothesis order_trans :
  forall a b c : A, order a b -> order b c -> order a c.

Hypothesis order_irrefl : forall x : A, ~ order x x.

End OrderedIrrefl.

End OrderedTheory.

Arguments ordered {A} order _.

Arguments ordered_nil {A} {order}.

Arguments ordered_one {A} {order} a.

Arguments ordered_cons {A} {order} a b l _ _.

Section OrderedMap.

Variables A B : Type.

Variable orderA : A -> A -> Prop.

Variable orderB : B -> B -> Prop.

Variable f : A -> B.

Hypothesis f_monotone :
  forall x y : A, orderA x y -> orderB (f x) (f y).


(* Extracted target lemma. *)
Lemma ordered_map :
  forall l,
    ordered orderA l ->
    ordered orderB (map f l).
Proof.
  intros l Hord.
  induction Hord as [|a|a b l Hab Htail IH].
  - simpl.
    constructor.
  - simpl.
    constructor.
  - simpl.
    constructor.
    + apply f_monotone.
      exact Hab.
    + exact IH.
Qed.

End OrderedMap.
End CoqLoad_0f91e8cf79fe.
