(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_adee3ac6e874.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma build_cases :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (t : btree A),
    @build A f l t ->
    l = t :: nil \/
    exists l2 : list (btree A), one_step f l l2 /\ @build A f l2 t.
Proof.
  intros A f l t Hbuild.
  inversion Hbuild; subst.
  - left; reflexivity.
  - right; exists l2; split; assumption.
Qed.

End CoqLoad_adee3ac6e874.
