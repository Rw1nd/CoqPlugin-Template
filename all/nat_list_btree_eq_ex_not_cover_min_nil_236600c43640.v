(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_fun_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_236600c43640.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.

Lemma build_fun_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    cover_min _ f l (proj1_sig (@build_fun A f l H)).
Proof.
  intros A f l H.
  exact (proj2_sig (@build_fun A f l H)).
Qed.


(* Extracted target lemma. *)
Lemma build_fun_exists :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    exists t : btree A, cover_min _ f l t.
Proof.
  intros A f l H.
  exists (proj1_sig (@build_fun A f l H)).
  apply build_fun_spec.
Qed.

End CoqLoad_236600c43640.
