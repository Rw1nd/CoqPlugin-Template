(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_boundary
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_deea894c82a5.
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

Lemma ordered_pairwise :
  forall l1 x l2 y l3,
    ordered (l1 ++ x :: (l2 ++ y :: l3)) ->
    order x y.
Proof.
  intros l1 x l2 y l3 Hord.
  pose proof (ordered_suffix l1 (x :: (l2 ++ y :: l3)) Hord) as Hsuf.
  eapply ordered_head_all.
  - exact Hsuf.
  - apply in_or_app.
    right.
    simpl.
    auto.
Qed.


(* Extracted target lemma. *)
Lemma ordered_boundary :
  forall l1 x y l2,
    ordered (l1 ++ x :: y :: l2) ->
    order x y.
Proof.
  intros l1 x y l2 Hord.
  change (ordered (l1 ++ x :: ([] ++ y :: l2))) in Hord.
  exact (ordered_pairwise l1 x [] y l2 Hord).
Qed.

End OrderedTransitivity.
End OrderedTheory.
End CoqLoad_deea894c82a5.
