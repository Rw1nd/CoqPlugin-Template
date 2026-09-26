(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_cont_Kblock_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6bc305ce32d.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_cont_Kblock_inv :
  forall (c : RTL.code) (map : mapping) k nd nexits ngoto nret rret cs,
    tr_cont c map (Kblock k) nd nexits ngoto nret rret cs ->
    exists nexits',
      nexits = nd :: nexits' /\
      tr_cont c map k nd nexits' ngoto nret rret cs.
Proof.
  intros c map k nd nexits ngoto nret rret cs H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_b6bc305ce32d.
