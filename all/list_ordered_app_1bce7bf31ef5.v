(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_suffix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bce7bf31ef5.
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


(* Extracted target lemma. *)
Lemma ordered_suffix :
  forall l1 l2,
    ordered (l1 ++ l2) ->
    ordered l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 H.
  - simpl in H.
    exact H.
  - simpl in H.
    apply IH.
    apply ordered_tail with (a := a).
    exact H.
Qed.

End OrderedTheory.
End CoqLoad_1bce7bf31ef5.
