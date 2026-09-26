(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_leaf_all_pbleaves_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d97897192cf.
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

Lemma inpb_all_pbleaves_incl :
  forall s t : pbtree A,
    inpb s t -> forall a : A, In a (all_pbleaves s) -> In a (all_pbleaves t).
Proof.
  intros s t H.
  induction H; intros a Ha; simpl in *.
  - exact Ha.
  - apply IHinpb.
    exact Ha.
  - apply IHinpb.
    exact Ha.
  - apply in_or_app.
    left.
    apply IHinpb.
    exact Ha.
  - apply in_or_app.
    right.
    apply IHinpb.
    exact Ha.
Qed.

Lemma inpb_leaf_all_pbleaves :
  forall a : A, forall t : pbtree A, inpb (pbleaf a) t -> In a (all_pbleaves t).
Proof.
  intros a t H.
  eapply inpb_all_pbleaves_incl.
  - exact H.
  - simpl.
    auto.
Qed.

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


(* Extracted target lemma. *)
Corollary inpb_leaf_all_pbleaves_iff :
  forall a : A, forall t : pbtree A, inpb (pbleaf a) t <-> In a (all_pbleaves t).
Proof.
  split.
  - apply inpb_leaf_all_pbleaves.
  - apply all_pbleaves_inpb_leaf.
Qed.

End PBTreeFacts.
End CoqLoad_9d97897192cf.
