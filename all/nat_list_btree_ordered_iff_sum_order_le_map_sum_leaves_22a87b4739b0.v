(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: ordered_sum_order_iff_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_22a87b4739b0.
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

Lemma ordered_sum_order_map :
  forall (A : Type) (f : A -> nat) (l : list (btree A)),
    ordered (sum_order f) l ->
    ordered Nat.le (map (sum_leaves f) l).
Proof.
  intros A f l Hord.
  induction Hord.
  - constructor.
  - simpl.
    constructor.
  - simpl.
    constructor.
    + exact H.
    + exact IHHord.
Qed.

Lemma ordered_map_sum_order :
  forall (A : Type) (f : A -> nat) (l : list (btree A)),
    ordered Nat.le (map (sum_leaves f) l) ->
    ordered (sum_order f) l.
Proof.
  intros A f l.
  induction l as [|a l IH]; intros Hord.
  - constructor.
  - destruct l as [|b l'].
    + constructor.
    + simpl in Hord.
      inversion Hord as [| | ? ? ? Hab Htail]; subst.
      constructor.
      * exact Hab.
      * apply IH.
        exact Htail.
Qed.


(* Extracted target lemma. *)
Theorem ordered_sum_order_iff_map :
  forall (A : Type) (f : A -> nat) (l : list (btree A)),
    ordered (sum_order f) l <-> ordered Nat.le (map (sum_leaves f) l).
Proof.
  intros A f l.
  split.
  - apply ordered_sum_order_map.
  - apply ordered_map_sum_order.
Qed.

End CoqLoad_22a87b4739b0.
