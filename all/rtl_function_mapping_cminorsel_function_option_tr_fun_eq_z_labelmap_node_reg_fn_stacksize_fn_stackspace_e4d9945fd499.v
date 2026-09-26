(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_fun_stacksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e4d9945fd499.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_fun_stacksize :
  forall (tf : RTL.function) (map : mapping) (f : CminorSel.function)
         ngoto nret rret,
    tr_fun tf map f ngoto nret rret ->
    tf.(fn_stacksize) = f.(CminorSel.fn_stackspace).
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End CoqLoad_e4d9945fd499.
