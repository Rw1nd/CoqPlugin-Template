(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_head_Forall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5fc40a4930d0.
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


(* Extracted target lemma. *)
Lemma ordered_head_Forall :
  forall a l,
    ordered (a :: l) ->
    Forall (fun x => order a x) l.
Proof.
  intros a l Hord.
  apply Forall_forall.
  intros x Hin.
  eapply ordered_head_all; eauto.
Qed.

End OrderedTransitivity.
End OrderedTheory.
End CoqLoad_5fc40a4930d0.
