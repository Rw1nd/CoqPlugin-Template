(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49e7a7fd792d.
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
Lemma ordered_prefix :
  forall l1 l2,
    ordered (l1 ++ l2) ->
    ordered l1.
Proof.
  induction l1 as [|a l1 IH]; intros l2 H.
  - constructor.
  - destruct l1 as [|b l1'].
    + constructor.
    + simpl in H.
      destruct (ordered_inv a b (l1' ++ l2) H) as [Hab Htail].
      constructor.
      * exact Hab.
      * apply (IH l2).
        exact Htail.
Qed.

End OrderedTheory.
End CoqLoad_49e7a7fd792d.
