(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: forest_leaves_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d23d56ef3c77.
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


(* Extracted target lemma. *)
Lemma forest_leaves_perm :
  forall (A : Type) (l1 l2 : list (btree A)),
    Permutation l1 l2 ->
    Permutation (forest_leaves l1) (forest_leaves l2).
Proof.
  intros A l1 l2 Hperm.
  induction Hperm.
  - constructor.
  - simpl.
    apply Permutation_app_head.
    exact IHHperm.
  - simpl.
    apply Permutation_app_swap_app.
  - eapply Permutation_trans.
    + exact IHHperm1.
    + exact IHHperm2.
Qed.

End CoqLoad_d23d56ef3c77.
