(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_invariant_apply
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cdbd2de09a63.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_invariant_apply:
  forall c0 c1 c2 pc,
    code_invariant c0 c1 c2 ->
    c0 ! pc = None ->
    c1 ! pc = c2 ! pc.
Proof.
  intros c0 c1 c2 pc H Hnone.
  unfold code_invariant in H.
  auto.
Qed.

End CoqLoad_cdbd2de09a63.
