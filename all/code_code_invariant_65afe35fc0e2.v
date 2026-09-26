(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_invariant_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_65afe35fc0e2.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_invariant_trans:
  forall c0 c1 c2 c3,
    code_invariant c0 c1 c2 ->
    code_invariant c0 c2 c3 ->
    code_invariant c0 c1 c3.
Proof.
  unfold code_invariant.
  intros c0 c1 c2 c3 H12 H23 pc Hnone.
  rewrite (H12 pc Hnone).
  auto.
Qed.

End CoqLoad_65afe35fc0e2.
