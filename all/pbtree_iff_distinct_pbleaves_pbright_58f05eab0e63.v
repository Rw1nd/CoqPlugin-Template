(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: distinct_pbleaves_pbright_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58f05eab0e63.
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

Lemma inpb_pbright_inv :
  forall t b : pbtree A, inpb t (pbright b) -> t = pbright b \/ inpb t b.
Proof.
  intros t b H.
  inversion H; subst; eauto.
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

Lemma distinct_pbleaves_pbright_inv :
  forall t : pbtree A, distinct_pbleaves (pbright t) -> distinct_pbleaves t.
Proof.
  intros t H t0 t1 t2 Hnode H01 H02.
  apply H with (t0 := t0) (t1 := t1) (t2 := t2); try assumption.
  eapply (inpb_right _ _ _ (pbleaf empty)).
  exact Hnode.
Qed.


(* Extracted target lemma. *)
Corollary distinct_pbleaves_pbright_iff :
  forall t : pbtree A, distinct_pbleaves (pbright t) <-> distinct_pbleaves t.
Proof.
  split.
  - apply distinct_pbleaves_pbright_inv.
  - apply distinct_pbleaves_pbright.
Qed.

End PBTreeFacts.
End CoqLoad_58f05eab0e63.
