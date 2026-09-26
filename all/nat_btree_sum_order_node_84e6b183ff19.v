(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: sum_order_right_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84e6b183ff19.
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

Lemma sum_leaves_node_eq :
  forall (A : Type) (f : A -> nat) (t1 t2 : btree A),
    sum_leaves f (node t1 t2) = sum_leaves f t1 + sum_leaves f t2.
Proof.
  intros A f t1 t2.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma sum_order_right_node :
  forall (A : Type) (f : A -> nat) (t1 t2 : btree A),
    sum_order f t2 (node t1 t2).
Proof.
  intros A f t1 t2.
  unfold sum_order.
  rewrite sum_leaves_node_eq.
  lia.
Qed.

End CoqLoad_84e6b183ff19.
