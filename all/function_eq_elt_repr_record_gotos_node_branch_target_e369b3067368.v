(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_target_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e369b3067368.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_target_eq:
  forall f pc1 pc2,
    Tunneling.U.repr (Tunneling.record_gotos f) pc1 = Tunneling.U.repr (Tunneling.record_gotos f) pc2 ->
    branch_target f pc1 = branch_target f pc2.
Proof.
  intros f pc1 pc2 H.
  unfold branch_target.
  exact H.
Qed.

End CoqLoad_e369b3067368.
