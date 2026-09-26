(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_locmap_lessdef_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb8cde634753.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_locmap_lessdef_trans:
  forall ls1 ls2 ls3,
    locmap_lessdef ls1 ls2 ->
    locmap_lessdef ls2 ls3 ->
    locmap_lessdef ls1 ls3.
Proof.
  unfold locmap_lessdef.
  intros ls1 ls2 ls3 H12 H23 l.
  specialize (H12 l).
  specialize (H23 l).
  eapply Val.lessdef_trans; eauto.
Qed.

End CoqLoad_bb8cde634753.
