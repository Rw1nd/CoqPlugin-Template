(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_NoDup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_79130fe090ac.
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

Lemma ordered_head :
  forall a b l,
    ordered (a :: b :: l) ->
    order a b.
Proof.
  intros a b l H.
  exact (proj1 (ordered_inv a b l H)).
Qed.

Section OrderedTransitivity.

Hypothesis order_trans :
  forall a b c : A, order a b -> order b c -> order a c.

Lemma ordered_head_all :
  forall a l x,
    ordered (a :: l) ->
    In x l ->
    order a x.
Proof.
  intros a l.
  revert a.
  induction l as [|b l IH]; intros a x Hord Hin.
  - inversion Hin.
  - simpl in Hin.
    destruct Hin as [Hx | Hin].
    + subst x.
      exact (ordered_head a b l Hord).
    + destruct (ordered_inv a b l Hord) as [Hab Htail].
      eapply order_trans.
      * exact Hab.
      * apply IH with (a := b); assumption.
Qed.

End OrderedTransitivity.

Section OrderedIrrefl.

Hypothesis order_trans :
  forall a b c : A, order a b -> order b c -> order a c.

Hypothesis order_irrefl : forall x : A, ~ order x x.


(* Extracted target lemma. *)
Lemma ordered_NoDup :
  forall l,
    ordered l ->
    NoDup l.
Proof.
  intros l Hord.
  induction Hord as [|a|a b l Hab Htail IH].
  - constructor.
  - constructor.
    + intros Hin.
      inversion Hin.
    + constructor.
  - constructor.
    + intros Hin.
      apply (order_irrefl a).
      eapply ordered_head_all.
      * exact order_trans.
      * exact (ordered_cons a b l Hab Htail).
      * exact Hin.
    + exact IH.
Qed.

End OrderedIrrefl.
End OrderedTheory.
End CoqLoad_79130fe090ac.
