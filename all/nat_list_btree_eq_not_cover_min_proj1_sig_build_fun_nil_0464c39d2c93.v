(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_fun_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0464c39d2c93.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma build_fun_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    cover_min _ f l (proj1_sig (@build_fun A f l H)).
Proof.
  intros A f l H.
  exact (proj2_sig (@build_fun A f l H)).
Qed.

End CoqLoad_0464c39d2c93.
