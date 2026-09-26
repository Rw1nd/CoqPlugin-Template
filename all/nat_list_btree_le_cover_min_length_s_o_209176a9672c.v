(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_min_length_positive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_209176a9672c.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.

Lemma huff_cover_nil_false :
  forall (A : Type) (t : btree A),
    ~ cover [] t.
Proof.
  intros A t Hc.
  remember (@nil (btree A)) as l eqn:Hl.
  induction Hc.
  - inversion Hl.
  - inversion Hl; subst.
    pose proof (Permutation_length H) as Hlen.
    simpl in Hlen. discriminate.
Qed.

Lemma huff_cover_length_positive :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t -> 1 <= length l.
Proof.
  intros A l t Hc.
  destruct l as [|u l'].
  - exfalso.
    apply (huff_cover_nil_false _ t).
    exact Hc.
  - simpl. lia.
Qed.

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
Lemma huff_cover_min_length_positive :
  forall (A : Type) (f : A -> nat) (l : list (btree A)) (t : btree A),
    cover_min f l t -> 1 <= length l.
Proof.
  intros A f l t Hmin.
  apply huff_cover_length_positive with (t := t).
  apply huff_cover_min_cover with (f := f).
  exact Hmin.
Qed.

End CoqLoad_209176a9672c.
