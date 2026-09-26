(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_target_def
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da3d37e8f4c0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_target_def:
  forall f pc,
    branch_target f pc = Tunneling.U.repr (Tunneling.record_gotos f) pc.
Proof.
  reflexivity.
Qed.

End CoqLoad_da3d37e8f4c0.
