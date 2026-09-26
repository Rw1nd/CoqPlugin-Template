(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_locmap_lessdef_apply
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6fc002319b8.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_locmap_lessdef_apply:
  forall ls1 ls2 l,
    locmap_lessdef ls1 ls2 ->
    Val.lessdef (ls1 l) (ls2 l).
Proof.
  intros ls1 ls2 l H.
  unfold locmap_lessdef in H.
  auto.
Qed.

End CoqLoad_b6fc002319b8.
