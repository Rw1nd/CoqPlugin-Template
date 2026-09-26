(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: ordered_tail_tail_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_121dcc49dec1.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export WeightTree Ordered SameSumLeaves.

From Coq Require Import List Lia Arith.Wf_nat.

Import ListNotations.

Definition one_step {A : Type} (f : A -> nat) (l1 l2 : list (btree A)) : Prop :=
  exists l3 : list (btree A),
    exists t1 : btree A,
      exists t2 : btree A,
        ordered (sum_order f) (t1 :: t2 :: l3) /\
        Permutation l1 (t1 :: t2 :: l3) /\
        Permutation l2 (node t1 t2 :: l3).

Fixpoint forest_sum {A : Type} (f : A -> nat) (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => sum_leaves f t + forest_sum f l'
  end.

Fixpoint leaves_of_tree {A : Type} (t : btree A) : list A :=
  match t with
  | leaf a => [a]
  | node t1 t2 => leaves_of_tree t1 ++ leaves_of_tree t2
  end.

Fixpoint forest_leaves {A : Type} (l : list (btree A)) : list A :=
  match l with
  | [] => []
  | t :: l' => leaves_of_tree t ++ forest_leaves l'
  end.

Lemma ordered_tail_lemma :
  forall (A : Type) (ord : A -> A -> Prop) (a : A) (l : list A),
    ordered ord (a :: l) ->
    ordered ord l.
Proof.
  intros A ord a l Hord.
  destruct l as [|b l'].
  - constructor.
  - inversion Hord; subst.
    assumption.
Qed.


(* Extracted target lemma. *)
Lemma ordered_tail_tail_lemma :
  forall (A : Type) (ord : A -> A -> Prop) (a b : A) (l : list A),
    ordered ord (a :: b :: l) ->
    ordered ord l.
Proof.
  intros A ord a b l Hord.
  apply ordered_tail_lemma with (a := b).
  apply ordered_tail_lemma with (a := a) in Hord.
  exact Hord.
Qed.

End CoqLoad_121dcc49dec1.
