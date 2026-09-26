(* Source: extracted_lemmas-gpt/Huffman/Huffman_11_theories_OrderedCover.v
   Target lemma: oc_app_eq_singleton_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fe92cc4cca2.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover.

Section OrderedCoverListFacts.

Variable X : Type.


(* Extracted target lemma. *)
Lemma oc_app_eq_singleton_inv :
  forall (l1 l2 : list X) (x : X),
    app l1 l2 = cons x nil ->
    (l1 = nil /\ l2 = cons x nil) \/
    (l1 = cons x nil /\ l2 = nil).
Proof.
  intros l1 l2 x H.
  destruct l1 as [| a l1'].
  - left. split.
    + reflexivity.
    + exact H.
  - destruct l1' as [| b l1''].
    + simpl in H. inversion H. subst. right. split; reflexivity.
    + simpl in H. discriminate H.
Qed.

End OrderedCoverListFacts.
End CoqLoad_6fe92cc4cca2.
