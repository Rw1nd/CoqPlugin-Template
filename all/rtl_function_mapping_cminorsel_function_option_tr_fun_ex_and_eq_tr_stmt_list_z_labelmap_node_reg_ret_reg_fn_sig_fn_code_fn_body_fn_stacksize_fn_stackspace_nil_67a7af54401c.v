(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_fun_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67a7af54401c.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_fun_inv :
  forall (tf : RTL.function) (map : mapping) (f : CminorSel.function)
         ngoto nret rret,
    tr_fun tf map f ngoto nret rret ->
    exists nentry r,
      rret = ret_reg f.(CminorSel.fn_sig) r /\
      tr_stmt tf.(fn_code) map f.(CminorSel.fn_body) nentry nret nil ngoto nret rret /\
      tf.(fn_stacksize) = f.(CminorSel.fn_stackspace).
Proof.
  intros tf map f ngoto nret rret H.
  inversion H; subst.
  repeat eexists; repeat split; eauto.
Qed.

End CoqLoad_67a7af54401c.
