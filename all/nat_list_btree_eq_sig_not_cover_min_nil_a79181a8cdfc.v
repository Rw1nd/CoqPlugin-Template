(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_fun_total
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a79181a8cdfc.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.


(* Extracted target lemma. *)
Lemma build_fun_total :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    {t : btree A | cover_min _ f l t}.
Proof.
  intros A f l H.
  exact (@build_fun A f l H).
Qed.

End CoqLoad_a79181a8cdfc.
