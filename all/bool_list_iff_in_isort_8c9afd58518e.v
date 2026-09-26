(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_isort_in_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c9afd58518e.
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

Lemma user_insert_perm :
  forall a l, Permutation (@insert A order_fun a l) (a :: l).
Proof.
  intros a l.
  induction l as [|b l IH]; simpl.
  - apply Permutation_refl.
  - destruct (order_fun a b) eqn:Hcmp.
    + apply Permutation_refl.
    + eapply Permutation_trans.
      * apply perm_skip.
        exact IH.
      * apply perm_swap.
Qed.

Lemma user_isort_perm :
  forall l, Permutation (@isort A order_fun l) l.
Proof.
  intros l.
  induction l as [|b l IH]; simpl.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply (user_insert_perm b (@isort A order_fun l)).
    + apply perm_skip.
      exact IH.
Qed.


(* Extracted target lemma. *)
Lemma user_isort_in_iff :
  forall x l, In x (@isort A order_fun l) <-> In x l.
Proof.
  intros x l.
  split; intro H.
  - eapply Permutation_in.
    + apply (user_isort_perm l).
    + exact H.
  - eapply Permutation_in.
    + apply Permutation_sym.
      apply (user_isort_perm l).
    + exact H.
Qed.

End BasicProperties.
End CoqLoad_8c9afd58518e.
