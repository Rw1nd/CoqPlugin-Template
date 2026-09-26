(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_Sorted_rel_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1a8263a0dfb4.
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

Lemma user_Sorted_rel_tail :
  forall x l, user_Sorted_rel leA (x :: l) -> user_Sorted_rel leA l.
Proof.
  intros x l H.
  inversion H; subst.
  assumption.
Qed.

Lemma user_Sorted_rel_head :
  forall x l, user_Sorted_rel leA (x :: l) -> Forall (leA x) l.
Proof.
  intros x l H.
  inversion H; subst.
  assumption.
Qed.


(* Extracted target lemma. *)
Lemma user_Sorted_rel_cons_inv :
  forall x l,
    user_Sorted_rel leA (x :: l) ->
    Forall (leA x) l /\ user_Sorted_rel leA l.
Proof.
  intros x l H.
  split.
  - apply user_Sorted_rel_head with (x := x).
    exact H.
  - apply user_Sorted_rel_tail with (x := x).
    exact H.
Qed.

End SortedProperties.
End CoqLoad_1a8263a0dfb4.
