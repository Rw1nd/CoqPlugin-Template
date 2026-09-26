(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: obuildf_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_491d303f9b41.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma obuildf_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil)
         (Hord : ordered (sum_order f) l),
    @build A f l (proj1_sig (@obuildf A f l H Hord)).
Proof.
  intros A f l H Hord.
  exact (proj2_sig (@obuildf A f l H Hord)).
Qed.

End CoqLoad_491d303f9b41.
