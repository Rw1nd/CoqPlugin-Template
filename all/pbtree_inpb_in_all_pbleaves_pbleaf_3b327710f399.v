(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: all_pbleaves_inpb_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b327710f399.
From Coq Require Import List Compare_dec Sorting.Permutation.

From Huffman Require Import AuxLib Code Build ISort UniqueKey PBTree.

Import ListNotations.

Set Implicit Arguments.

Section PBTreeFacts.

Context {A : Type}.

Variable empty : A.

Definition prefix_false_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, false :: b1)
  end.

Definition prefix_true_pair (v : A * list bool) : A * list bool :=
  match v with
  | (a1, b1) => (a1, true :: b1)
  end.


(* Extracted target lemma. *)
Lemma all_pbleaves_inpb_leaf :
  forall a : A, forall t : pbtree A, In a (all_pbleaves t) -> inpb (pbleaf a) t.
Proof.
  intros a t.
  induction t as [b|t IH|t IH|t1 IH1 t2 IH2]; simpl.
  - intros [H | H].
    + subst.
      constructor.
    + contradiction.
  - intro H.
    eapply (inpb_left _ (pbleaf a) t (pbleaf empty)).
    apply IH.
    exact H.
  - intro H.
    eapply (inpb_right _ (pbleaf a) t (pbleaf empty)).
    apply IH.
    exact H.
  - intro H.
    apply in_app_iff in H.
    destruct H as [H | H].
    + eapply inpb_node_l.
      apply IH1.
      exact H.
    + eapply inpb_node_r.
      apply IH2.
      exact H.
Qed.

End PBTreeFacts.
End CoqLoad_3b327710f399.
