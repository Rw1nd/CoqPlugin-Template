(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_in_insert_old
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e890acc30231.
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

Lemma user_in_insert_iff :
  forall x a l, In x (@insert A order_fun a l) <-> a = x \/ In x l.
Proof.
  intros x a l.
  induction l as [|b l IH]; simpl.
  - split; intro H.
    + destruct H as [H | H].
      * left; exact H.
      * contradiction.
    + destruct H as [H | H].
      * left; exact H.
      * contradiction.
  - destruct (order_fun a b) eqn:Hcmp.
    + split; intro H.
      * destruct H as [H | [H | H]].
        -- left; exact H.
        -- right; left; exact H.
        -- right; right; exact H.
      * destruct H as [H | [H | H]].
        -- left; exact H.
        -- right; left; exact H.
        -- right; right; exact H.
    + split; intro H.
      * destruct H as [H | H].
        -- right; left; exact H.
        -- apply IH in H.
           destruct H as [H | H].
           ++ left; exact H.
           ++ right; right; exact H.
      * destruct H as [H | [H | H]].
        -- right.
           apply IH.
           left; exact H.
        -- left; exact H.
        -- right.
           apply IH.
           right; exact H.
Qed.


(* Extracted target lemma. *)
Lemma user_in_insert_old :
  forall x a l, In x l -> In x (@insert A order_fun a l).
Proof.
  intros x a l H.
  apply (proj2 (user_in_insert_iff x a l)).
  right.
  exact H.
Qed.

End BasicProperties.
End CoqLoad_e890acc30231.
