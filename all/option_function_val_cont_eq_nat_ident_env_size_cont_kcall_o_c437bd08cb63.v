(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_call
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c437bd08cb63.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_call :
  forall optid f sp e k,
    size_cont (Kcall optid f sp e k) = 0%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_c437bd08cb63.
