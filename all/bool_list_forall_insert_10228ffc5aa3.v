(* Source: extracted_lemmas-gpt/Huffman/Huffman_14_theories_ISort.v
   Target lemma: user_Forall_insert
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_10228ffc5aa3.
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
Lemma user_Forall_insert :
  forall (P : A -> Prop) a l,
    P a ->
    Forall P l ->
    Forall P (@insert A order_fun a l).
Proof.
  intros P a l Ha Hl.
  induction Hl; simpl.
  - constructor.
    + exact Ha.
    + constructor.
  - destruct (order_fun a x) eqn:Hcmp.
    + constructor.
      * exact Ha.
      * constructor.
        -- exact H.
        -- exact Hl.
    + constructor.
      * exact H.
      * exact IHHl.
Qed.

End BasicProperties.
End CoqLoad_10228ffc5aa3.
