(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: obuildf_total
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9744fe36dc49.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma obuildf_total :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil)
         (Hord : ordered (sum_order f) l),
    {t : btree A | @build A f l t}.
Proof.
  intros A f l H Hord.
  exact (@obuildf A f l H Hord).
Qed.

End CoqLoad_9744fe36dc49.
