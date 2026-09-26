(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_step_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_51ab204e0714.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma build_step_intro :
  forall {A : Type} {f : A -> nat} (t : btree A) (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    @build A f l2 t ->
    @build A f l1 t.
Proof.
  intros A f t l1 l2 Hstep Hbuild.
  eapply build_step; eauto.
Qed.

End CoqLoad_51ab204e0714.
