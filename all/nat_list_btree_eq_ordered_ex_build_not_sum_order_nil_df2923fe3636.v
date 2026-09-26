(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: obuildf_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_df2923fe3636.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.

Lemma obuildf_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil)
         (Hord : ordered (sum_order f) l),
    @build A f l (proj1_sig (@obuildf A f l H Hord)).
Proof.
  intros A f l H Hord.
  exact (proj2_sig (@obuildf A f l H Hord)).
Qed.


(* Extracted target lemma. *)
Lemma obuildf_exists :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil)
         (Hord : ordered (sum_order f) l),
    exists t : btree A, @build A f l t.
Proof.
  intros A f l H Hord.
  exists (proj1_sig (@obuildf A f l H Hord)).
  apply obuildf_spec.
Qed.

End CoqLoad_df2923fe3636.
