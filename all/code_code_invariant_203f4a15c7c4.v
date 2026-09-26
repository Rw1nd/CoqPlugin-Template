(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_invariant_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_203f4a15c7c4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_invariant_sym:
  forall c0 c1 c2,
    code_invariant c0 c1 c2 ->
    code_invariant c0 c2 c1.
Proof.
  unfold code_invariant.
  intros c0 c1 c2 H pc Hnone.
  symmetry.
  auto.
Qed.

End CoqLoad_203f4a15c7c4.
