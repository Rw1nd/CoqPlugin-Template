(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: one_step_preserves_forest_sum
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6ab5ce0eeb3f.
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

Lemma forest_sum_perm :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    Permutation l1 l2 ->
    forest_sum f l1 = forest_sum f l2.
Proof.
  intros A f l1 l2 Hperm.
  induction Hperm.
  - reflexivity.
  - simpl.
    now rewrite IHHperm.
  - simpl.
    lia.
  - now rewrite IHHperm1, IHHperm2.
Qed.

Lemma forest_sum_merge :
  forall (A : Type) (f : A -> nat)
         (t1 t2 : btree A) (l : list (btree A)),
    forest_sum f (t1 :: t2 :: l) = forest_sum f (node t1 t2 :: l).
Proof.
  intros A f t1 t2 l.
  simpl.
  lia.
Qed.

Lemma one_step_inv :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    exists l3 : list (btree A),
      exists t1 : btree A,
        exists t2 : btree A,
          ordered (sum_order f) (t1 :: t2 :: l3) /\
          Permutation l1 (t1 :: t2 :: l3) /\
          Permutation l2 (node t1 t2 :: l3).
Proof.
  intros A f l1 l2 H.
  unfold one_step in H.
  exact H.
Qed.


(* Extracted target lemma. *)
Theorem one_step_preserves_forest_sum :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    forest_sum f l1 = forest_sum f l2.
Proof.
  intros A f l1 l2 Hstep.
  destruct (one_step_inv A f l1 l2 Hstep) as [l3 [t1 [t2 [_ [Hperm1 Hperm2]]]]].
  transitivity (forest_sum f (t1 :: t2 :: l3)).
  - apply forest_sum_perm.
    exact Hperm1.
  - transitivity (forest_sum f (node t1 t2 :: l3)).
    + apply forest_sum_merge.
    + symmetry.
      apply forest_sum_perm.
      exact Hperm2.
Qed.

End CoqLoad_6ab5ce0eeb3f.
