(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_one_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5ef642ac063c.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma build_one_intro :
  forall {A : Type} {f : A -> nat} (t : btree A),
    @build A f (t :: nil) t.
Proof.
  intros A f t.
  apply build_one.
Qed.

End CoqLoad_5ef642ac063c.
