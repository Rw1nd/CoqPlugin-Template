(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_singleton_result
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31fa36d2e7b4.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.


(* Extracted target lemma. *)
Lemma huff_cover_singleton_result :
  forall (A : Type) (t u : btree A),
    cover [t] u -> u = t.
Proof.
  intros A t u Hc.
  remember [t] as l eqn:Hl.
  induction Hc.
  - inversion Hl. reflexivity.
  - inversion Hl; subst.
    pose proof (Permutation_length H) as Hlen.
    simpl in Hlen. discriminate.
Qed.

End CoqLoad_31fa36d2e7b4.
