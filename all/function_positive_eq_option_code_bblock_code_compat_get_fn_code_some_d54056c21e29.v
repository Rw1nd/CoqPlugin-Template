(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_compat_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d54056c21e29.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_compat_lookup:
  forall fn c pc b,
    code_compat fn c ->
    c ! pc = Some b ->
    (fn_code fn) ! pc = Some b.
Proof.
  intros fn c pc b Hcompat Hget.
  unfold code_compat in Hcompat.
  eauto.
Qed.

End CoqLoad_d54056c21e29.
