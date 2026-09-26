(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_cont_Kstop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fda57581b77b.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_cont_Kstop_inv :
  forall (c : RTL.code) (map : mapping) nd nexits ngoto nret rret cs,
    tr_cont c map Kstop nd nexits ngoto nret rret cs ->
    nd = nret /\
    nexits = nil /\
    c ! nret = Some (Ireturn rret) /\
    match_stacks Kstop cs.
Proof.
  intros c map nd nexits ngoto nret rret cs H.
  inversion H; subst.
  repeat split; auto.
Qed.

End CoqLoad_fda57581b77b.
