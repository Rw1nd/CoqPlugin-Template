(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: buildf_exists
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_382042fdc09d.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.

Lemma buildf_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    @build A f l (proj1_sig (@buildf A f l H)).
Proof.
  intros A f l H.
  exact (proj2_sig (@buildf A f l H)).
Qed.


(* Extracted target lemma. *)
Lemma buildf_exists :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil),
    exists t : btree A, @build A f l t.
Proof.
  intros A f l H.
  exists (proj1_sig (@buildf A f l H)).
  apply buildf_spec.
Qed.

End CoqLoad_382042fdc09d.
