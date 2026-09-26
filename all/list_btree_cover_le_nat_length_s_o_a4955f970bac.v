(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_length_positive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4955f970bac.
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

End CoqLoad_a4955f970bac.
