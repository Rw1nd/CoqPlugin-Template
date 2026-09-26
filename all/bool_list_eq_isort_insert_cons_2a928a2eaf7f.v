(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_isort_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a928a2eaf7f.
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
Lemma user_isort_cons :
  forall b l,
    @isort A order_fun (b :: l) = @insert A order_fun b (@isort A order_fun l).
Proof.
  reflexivity.
Qed.

End BasicProperties.
End CoqLoad_2a928a2eaf7f.
