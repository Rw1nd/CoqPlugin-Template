(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_compat_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a62ec155ed18.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_compat_none:
  forall fn c pc,
    code_compat fn c ->
    (fn_code fn) ! pc = None ->
    c ! pc = None.
Proof.
  intros fn c pc Hcompat Hnone.
  destruct (c ! pc) as [b|] eqn:Hget; auto.
  exfalso.
  unfold code_compat in Hcompat.
  specialize (Hcompat pc b Hget).
  rewrite Hnone in Hcompat.
  discriminate.
Qed.

End CoqLoad_a62ec155ed18.
