(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_leaf_count_nonzero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b632ae6c8f8e.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.

Fixpoint huff_leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node t1 t2 => huff_leaf_count t1 + huff_leaf_count t2
  end.

Fixpoint huff_forest_leaf_count {A : Type} (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => huff_leaf_count t + huff_forest_leaf_count l'
  end.

Lemma huff_leaf_count_positive :
  forall (A : Type) (t : btree A),
    1 <= huff_leaf_count t.
Proof.
  intros A t.
  induction t.
  - simpl. lia.
  - simpl. lia.
Qed.

Lemma huff_forest_leaf_count_perm :
  forall (A : Type) (l1 l2 : list (btree A)),
    Permutation l1 l2 ->
    huff_forest_leaf_count l1 = huff_forest_leaf_count l2.
Proof.
  intros A l1 l2 Hperm.
  induction Hperm; simpl; lia.
Qed.

Lemma huff_cover_leaf_count_preserved :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t ->
    huff_leaf_count t = huff_forest_leaf_count l.
Proof.
  intros A l t Hc.
  induction Hc as [t|l1 l2 t1 t2 t3 Hperm Hc IH].
  - simpl. lia.
  - assert (Hcount : huff_forest_leaf_count l1 = huff_forest_leaf_count (t1 :: t2 :: l2)).
    { apply huff_forest_leaf_count_perm. exact Hperm. }
    rewrite Hcount.
    simpl. simpl in IH. lia.
Qed.


(* Extracted target lemma. *)
Lemma huff_cover_leaf_count_nonzero :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t ->
    huff_forest_leaf_count l <> 0.
Proof.
  intros A l t Hc Hzero.
  pose proof (huff_leaf_count_positive A t) as Hpos.
  pose proof (huff_cover_leaf_count_preserved A l t Hc) as Hcount.
  rewrite Hcount in Hpos.
  lia.
Qed.

End CoqLoad_b632ae6c8f8e.
