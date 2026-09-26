(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: pbbuild_singleton_distinct_pbleaves
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c8b6269f3ad.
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

Lemma inpb_pbleft_inv :
  forall t b : pbtree A, inpb t (pbleft b) -> t = pbleft b \/ inpb t b.
Proof.
  intros t b H.
  inversion H; subst; eauto.
Qed.

Lemma inpb_pbright_inv :
  forall t b : pbtree A, inpb t (pbright b) -> t = pbright b \/ inpb t b.
Proof.
  intros t b H.
  inversion H; subst; eauto.
Qed.

Lemma distinct_pbleaves_pbleaf :
  forall a : A, distinct_pbleaves (pbleaf a).
Proof.
  intros a t0 t1 t2 Hnode H01 H02.
  inversion Hnode.
Qed.

Lemma distinct_pbleaves_pbleft :
  forall t : pbtree A, distinct_pbleaves t -> distinct_pbleaves (pbleft t).
Proof.
  intros t H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  apply inpb_pbleft_inv in Hnode.
  destruct Hnode as [Heq | Hsub].
  - discriminate.
  - exact Hsub.
Qed.

Lemma distinct_pbleaves_pbright :
  forall t : pbtree A, distinct_pbleaves t -> distinct_pbleaves (pbright t).
Proof.
  intros t H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  apply inpb_pbright_inv in Hnode.
  destruct Hnode as [Heq | Hsub].
  - discriminate.
  - exact Hsub.
Qed.

Lemma distinct_pbleaves_pbadd_from_empty_leaf :
  forall a : A, forall bits : list bool,
    distinct_pbleaves (pbadd empty a (pbleaf empty) bits).
Proof.
  intros a bits.
  induction bits as [|b bits IH]; simpl.
  - apply distinct_pbleaves_pbleaf.
  - destruct b; simpl.
    + apply distinct_pbleaves_pbright.
      exact IH.
    + apply distinct_pbleaves_pbleft.
      exact IH.
Qed.


(* Extracted target lemma. *)
Corollary pbbuild_singleton_distinct_pbleaves :
  forall x : A * list bool, distinct_pbleaves (pbbuild empty [x]).
Proof.
  intros [a bits].
  simpl.
  apply distinct_pbleaves_pbadd_from_empty_leaf.
Qed.

End PBTreeFacts.
End CoqLoad_2c8b6269f3ad.
