(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_Forall_leA_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4409a1fa99e7.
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


(* Extracted target lemma. *)
Lemma user_Forall_leA_trans :
  forall a b l,
    leA a b ->
    Forall (leA b) l ->
    Forall (leA a) l.
Proof.
  intros a b l Hab Hfor.
  induction Hfor.
  - constructor.
  - constructor.
    + eapply leA_trans.
      * exact Hab.
      * exact H.
    + exact IHHfor.
Qed.

End SortedProperties.
End CoqLoad_4409a1fa99e7.
