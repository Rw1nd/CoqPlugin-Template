(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_min_leaf_count_preserved
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5418ecf8bb6b.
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

Fixpoint huff_forest_sum_leaves {A : Type} (f : A -> nat) (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => sum_leaves f t + huff_forest_sum_leaves f l'
  end.

Lemma huff_cover_min_cover :
  forall (A : Type) (f : A -> nat) (l : list (btree A)) (t : btree A),
    cover_min f l t -> cover l t.
Proof.
  intros A f l t Hmin.
  exact (proj1 Hmin).
Qed.


(* Extracted target lemma. *)
Lemma huff_cover_min_leaf_count_preserved :
  forall (A : Type) (f : A -> nat) (l : list (btree A)) (t : btree A),
    cover_min f l t ->
    huff_leaf_count t = huff_forest_leaf_count l.
Proof.
  intros A f l t Hmin.
  apply huff_cover_leaf_count_preserved.
  apply huff_cover_min_cover with (f := f).
  exact Hmin.
Qed.

End CoqLoad_5418ecf8bb6b.
