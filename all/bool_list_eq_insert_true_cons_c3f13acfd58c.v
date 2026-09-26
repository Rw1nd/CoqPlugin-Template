(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_cons_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c3f13acfd58c.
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


(* Extracted target lemma. *)
Lemma user_insert_cons_true :
  forall a b l,
    order_fun a b = true ->
    @insert A order_fun a (b :: l) = a :: b :: l.
Proof.
  intros a b l H.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End BasicProperties.
End CoqLoad_c3f13acfd58c.
