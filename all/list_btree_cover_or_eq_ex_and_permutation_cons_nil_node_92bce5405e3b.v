(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_decompose
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_92bce5405e3b.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.


(* Extracted target lemma. *)
Lemma huff_cover_decompose :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t ->
    l = [t] \/
    exists t1 t2 l2,
      Permutation l (t1 :: t2 :: l2) /\
      cover (node t1 t2 :: l2) t.
Proof.
  intros A l t Hc.
  inversion Hc; subst.
  - left. reflexivity.
  - right. eauto.
Qed.

End CoqLoad_92bce5405e3b.
