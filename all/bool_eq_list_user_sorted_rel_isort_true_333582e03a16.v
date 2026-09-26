(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_isort_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_333582e03a16.
From Coq Require Import List Sorting.Permutation.

From Huffman Require Import Ordered.

Import ListNotations.

Fixpoint insert (A : Set) (order_fun : A -> A -> bool) (a : A) (l : list A) : list A :=
  match l with
  | [] => [a]
  | b :: l' =>
      if order_fun a b then a :: b :: l' else b :: insert A order_fun a l'
  end.

Fixpoint isort (A : Set) (order_fun : A -> A -> bool) (l : list A) : list A :=
  match l with
  | [] => []
  | b :: l' => insert A order_fun b (isort A order_fun l')
  end.

Section BasicProperties.

Context {A : Set}.

Variable order_fun : A -> A -> bool.

Lemma user_insert_front_if_all_true :
  forall a l,
    Forall (fun x => order_fun a x = true) l ->
    @insert A order_fun a l = a :: l.
Proof.
  intros a l H.
  destruct l as [|b l].
  - reflexivity.
  - inversion H as [|b' l' Hb Htail]; subst.
    simpl.
    rewrite Hb.
    reflexivity.
Qed.

End BasicProperties.

Section SortedDefinition.

Context {A : Set}.

Variable leA : A -> A -> Prop.

Inductive user_Sorted_rel : list A -> Prop :=
| user_Sorted_rel_nil : user_Sorted_rel []
| user_Sorted_rel_cons :
    forall x l,
      Forall (leA x) l ->
      user_Sorted_rel l ->
      user_Sorted_rel (x :: l).

End SortedDefinition.

Arguments user_Sorted_rel {A} leA _.

Arguments user_Sorted_rel_nil {A leA}.

Arguments user_Sorted_rel_cons {A leA} x l _ _.

Section SortedProperties.

Context {A : Set}.

Variable leA : A -> A -> Prop.

Variable order_fun : A -> A -> bool.

Hypothesis order_fun_true :
  forall x y, order_fun x y = true -> leA x y.

Hypothesis order_fun_false :
  forall x y, order_fun x y = false -> leA y x.

Hypothesis leA_refl :
  forall x, leA x x.

Hypothesis leA_trans :
  forall x y z, leA x y -> leA y z -> leA x z.

End SortedProperties.

Section IdempotenceProperties.

Context {A : Set}.

Variable leA : A -> A -> Prop.

Variable order_fun : A -> A -> bool.

Hypothesis order_fun_complete :
  forall x y, leA x y -> order_fun x y = true.

Lemma user_insert_front :
  forall a l,
    Forall (leA a) l ->
    @insert A order_fun a l = a :: l.
Proof.
  intros a l H.
  apply (@user_insert_front_if_all_true A order_fun).
  induction H as [|x l Hx Hfor IH].
  - constructor.
  - constructor.
    + apply order_fun_complete.
      exact Hx.
    + exact IH.
Qed.


(* Extracted target lemma. *)
Lemma user_isort_idempotent :
  forall l,
    user_Sorted_rel leA l ->
    @isort A order_fun l = l.
Proof.
  intros l Hsorted.
  induction Hsorted as [|b l Hbl Hsorted IH]; simpl.
  - reflexivity.
  - rewrite IH.
    apply user_insert_front.
    exact Hbl.
Qed.

End IdempotenceProperties.
End CoqLoad_333582e03a16.
