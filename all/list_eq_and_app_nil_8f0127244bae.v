(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_app_eq_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f0127244bae.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover.

Section OrderedCoverListFacts.

Variable X : Type.


(* Extracted target lemma. *)
Lemma oc_app_eq_nil_inv :
  forall (l1 l2 : list X),
    app l1 l2 = nil ->
    l1 = nil /\ l2 = nil.
Proof.
  intros l1 l2 H.
  destruct l1 as [| a l1'].
  - simpl in H. split.
    + reflexivity.
    + exact H.
  - simpl in H. discriminate H.
Qed.

End OrderedCoverListFacts.
End CoqLoad_8f0127244bae.
