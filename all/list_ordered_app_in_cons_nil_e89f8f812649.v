(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_last_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e89f8f812649.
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

Lemma ordered_prefix_rel :
  forall l1 x l2,
    ordered (l1 ++ x :: l2) ->
    Forall (fun y => order y x) l1.
Proof.
  induction l1 as [|a l1 IH]; intros x l2 Hord.
  - constructor.
  - destruct l1 as [|b l1'].
    + simpl in Hord.
      constructor.
      * exact (ordered_head a x l2 Hord).
      * constructor.
    + simpl in Hord.
      destruct (ordered_inv a b (l1' ++ x :: l2) Hord) as [Hab Htail].
      constructor.
      * eapply order_trans.
        { exact Hab. }
        { eapply ordered_head_all.
          - exact Htail.
          - apply in_or_app.
            right.
            simpl.
            auto. }
      * apply (IH x l2).
        exact Htail.
Qed.

Lemma ordered_last_all :
  forall l x,
    ordered (l ++ [x]) ->
    Forall (fun y => order y x) l.
Proof.
  intros l x Hord.
  replace (l ++ [x]) with (l ++ x :: []) in Hord by reflexivity.
  exact (ordered_prefix_rel l x [] Hord).
Qed.


(* Extracted target lemma. *)
Lemma ordered_last_bound :
  forall l x y,
    ordered (l ++ [x]) ->
    In y l ->
    order y x.
Proof.
  intros l x y Hord Hin.
  pose proof (ordered_last_all l x Hord) as Hall.
  pose proof
    (proj1 (@Forall_forall A (fun y0 : A => order y0 x) l) Hall)
    as Hall_forall.
  exact (Hall_forall y Hin).
Qed.

End OrderedTransitivity.
End OrderedTheory.
End CoqLoad_e89f8f812649.
