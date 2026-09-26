(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: buildf_total
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d571184aef2e.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma buildf_total :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    {t : btree A | @build A f l t}.
Proof.
  intros A f l H.
  exact (@buildf A f l H).
Qed.

End CoqLoad_d571184aef2e.
