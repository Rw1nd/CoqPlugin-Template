(* Source: extracted_lemmas-gpt/Huffman/Huffman_12_theories_Ordered.v
   Target lemma: ordered_rev
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc3b0a7c6ca9.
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

Lemma ordered_app_one :
  forall l x,
    ordered l ->
    Forall (fun y => order y x) l ->
    ordered (l ++ [x]).
Proof.
  intros l x Hord Hall.
  apply ordered_app.
  - exact Hord.
  - constructor.
  - intros y z Hy Hz.
    simpl in Hz.
    destruct Hz as [Hz|[]].
    subst z.
    (* From [Hall : Forall (fun y => order y x) l] and [In y l],
       extract the corresponding [order y x]. *)
    pose proof
      (proj1 (@Forall_forall A (fun y0 => order y0 x) l) Hall)
      as Hall_forall.
    exact (Hall_forall y Hy).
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

End OrderedMap.

Section OrderedReverse.

Variable A : Type.

Variable order : A -> A -> Prop.

Hypothesis order_trans :
  forall a b c : A, order a b -> order b c -> order a c.


(* Extracted target lemma. *)
Lemma ordered_rev :
  forall l,
    ordered order l ->
    ordered (fun x y : A => order y x) (rev l).
Proof.
  intros l Hord.
  induction Hord as [|a|a b l Hab Htail IH].
  - simpl.
    constructor.
  - simpl.
    constructor.
  - simpl.
    apply (@ordered_app_one A (fun x y : A => order y x)).
    + exact IH.
    + apply Forall_forall.
      intros y Hy.
      apply in_rev in Hy.
      (* Now [Hy : In y (rev (rev l ++ [b]))]. *)
      rewrite rev_app_distr in Hy.
      simpl in Hy.
      rewrite rev_involutive in Hy.
      simpl in Hy.
      eapply (@ordered_head_all A order).
      * exact order_trans.
      * apply ordered_cons; eauto.
      * exact Hy.
Qed.

End OrderedReverse.
End CoqLoad_fc3b0a7c6ca9.
