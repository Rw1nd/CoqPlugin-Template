(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_02de1110f0d6.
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
Lemma user_insert_length :
  forall a l, length (@insert A order_fun a l) = S (length l).
Proof.
  intros a l.
  induction l as [|b l IH]; simpl.
  - reflexivity.
  - destruct (order_fun a b); simpl.
    + reflexivity.
    + rewrite IH.
      reflexivity.
Qed.

End BasicProperties.
End CoqLoad_02de1110f0d6.
