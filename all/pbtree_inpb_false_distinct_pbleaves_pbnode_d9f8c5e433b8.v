(* Source: extracted_lemmas-gpt/Huffman/Huffman_5_theories_PBTree.v
   Target lemma: distinct_pbleaves_pbnode_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d9f8c5e433b8.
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

Lemma inpb_pbnode_inv :
  forall t l r : pbtree A,
    inpb t (pbnode l r) -> t = pbnode l r \/ inpb t l \/ inpb t r.
Proof.
  intros t l r H.
  inversion H; subst; eauto.
Qed.


(* Extracted target lemma. *)
Lemma distinct_pbleaves_pbnode_intro :
  forall l r : pbtree A,
    distinct_pbleaves l ->
    distinct_pbleaves r ->
    (forall t0 : pbtree A, inpb t0 l -> inpb t0 r -> False) ->
    distinct_pbleaves (pbnode l r).
Proof.
  intros l r Hl Hr Hdis t0 t1 t2 Hnode H01 H02.
  apply inpb_pbnode_inv in Hnode.
  destruct Hnode as [Heq | [Hsub | Hsub]].
  - inversion Heq; subst.
    eapply Hdis; eauto.
  - eapply Hl; eauto.
  - eapply Hr; eauto.
Qed.

End PBTreeFacts.
End CoqLoad_d9f8c5e433b8.
