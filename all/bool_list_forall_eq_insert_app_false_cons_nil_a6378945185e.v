(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_at_end_if_all_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a6378945185e.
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
Lemma user_insert_at_end_if_all_false :
  forall a l,
    Forall (fun x => order_fun a x = false) l ->
    @insert A order_fun a l = l ++ [a].
Proof.
  intros a l H.
  induction H; simpl.
  - reflexivity.
  - rewrite H.
    simpl.
    f_equal.
    exact IHForall.
Qed.

End BasicProperties.
End CoqLoad_a6378945185e.
