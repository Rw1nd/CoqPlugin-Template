(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: inpb_leaf_all_pbleaves
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce46142ba6ba.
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


(* Extracted target lemma. *)
Lemma inpb_leaf_all_pbleaves :
  forall a : A, forall t : pbtree A, inpb (pbleaf a) t -> In a (all_pbleaves t).
Proof.
  intros a t H.
  eapply inpb_all_pbleaves_incl.
  - exact H.
  - simpl.
    auto.
Qed.

End PBTreeFacts.
End CoqLoad_ce46142ba6ba.
