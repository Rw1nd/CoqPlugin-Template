(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_front_if_all_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_420da1355263.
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
End CoqLoad_420da1355263.
