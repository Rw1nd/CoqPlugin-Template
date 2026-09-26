(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_55ad09711026.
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


(* Extracted target lemma. *)
Lemma huff_cover_nonempty :
  forall (A : Type) (l : list (btree A)) (t : btree A),
    cover l t -> l <> [].
Proof.
  intros A l t Hc Heq.
  subst l.
  apply (huff_cover_nil_false _ t).
  exact Hc.
Qed.

End CoqLoad_55ad09711026.
