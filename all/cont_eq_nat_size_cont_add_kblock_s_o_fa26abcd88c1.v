(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_Kblock
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa26abcd88c1.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_Kblock :
  forall k,
    size_cont (Kblock k) = Nat.add (size_cont k) 1.
Proof.
  reflexivity.
Qed.

End CoqLoad_fa26abcd88c1.
