(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_app_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa88b488c872.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover.

Section OrderedCoverListFacts.

Variable X : Type.


(* Extracted target lemma. *)
Lemma oc_app_assoc :
  forall (l1 l2 l3 : list X),
    app (app l1 l2) l3 = app l1 (app l2 l3).
Proof.
  induction l1 as [| a l1 IH]; intros l2 l3.
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End OrderedCoverListFacts.
End CoqLoad_fa88b488c872.
