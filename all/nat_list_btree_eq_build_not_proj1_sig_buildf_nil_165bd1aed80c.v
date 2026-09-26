(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: buildf_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_165bd1aed80c.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma buildf_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    @build A f l (proj1_sig (@buildf A f l H)).
Proof.
  intros A f l H.
  exact (proj2_sig (@buildf A f l H)).
Qed.

End CoqLoad_165bd1aed80c.
