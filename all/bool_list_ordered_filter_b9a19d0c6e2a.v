(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_filter
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b9a19d0c6e2a.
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
Lemma ordered_filter :
  forall (f : A -> bool) l,
    ordered l ->
    ordered (filter f l).
Proof.
  intros f l Hord.
  induction Hord as [|a|a b l Hab Htail IH].
  - simpl.
    constructor.
  - simpl.
    destruct (f a); constructor.
  - simpl.
    destruct (f a) eqn:Ha; destruct (f b) eqn:Hb.
    + constructor.
      * exact Hab.
      * simpl in IH.
        rewrite Hb in IH.
        exact IH.
    + destruct (filter f l) as [|c tl] eqn:Hflt.
      * constructor.
      * constructor.
        { eapply order_trans.
          - exact Hab.
          - assert (Hin_filter : In c (filter f l)).
            { rewrite Hflt. simpl. auto. }
            apply filter_In in Hin_filter.
            destruct Hin_filter as [Hin _].
            eapply ordered_head_all.
            + exact Htail.
            + exact Hin. }
        { assert (Hflt_ord : ordered (filter f l)).
          { simpl in IH.
            rewrite Hb in IH.
            exact IH. }
          rewrite Hflt in Hflt_ord.
          exact Hflt_ord. }
    + simpl in IH.
      rewrite Hb in IH.
      exact IH.
    + simpl in IH.
      rewrite Hb in IH.
      exact IH.
Qed.

End OrderedTransitivity.
End OrderedTheory.
End CoqLoad_b9a19d0c6e2a.
