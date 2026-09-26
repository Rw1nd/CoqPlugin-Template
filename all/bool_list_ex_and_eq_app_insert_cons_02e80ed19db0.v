(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_insert_split
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_02e80ed19db0.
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
Lemma user_insert_split :
  forall a l,
    exists l1 l2,
      l = l1 ++ l2 /\
      @insert A order_fun a l = l1 ++ (a :: l2).
Proof.
  intros a l.
  induction l as [|b l IH]; simpl.
  - exists [], [].
    split; reflexivity.
  - destruct (order_fun a b) eqn:Hcmp.
    + exists [], (b :: l).
      split; reflexivity.
    + destruct IH as [l1 [l2 [Hl Hins]]].
      exists (b :: l1), l2.
      split.
      * simpl.
        rewrite Hl.
        reflexivity.
      * simpl.
        simpl.
        rewrite Hins.
        reflexivity.
Qed.

End BasicProperties.
End CoqLoad_02e80ed19db0.
