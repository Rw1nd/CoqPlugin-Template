(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_return_regs_reg_caller_save
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5dd005fdecd0.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_return_regs_reg_caller_save:
  forall caller callee r,
    is_callee_save r = false ->
    return_regs caller callee (R r) = callee (R r).
Proof.
  intros caller callee r H.
  unfold return_regs.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_5dd005fdecd0.
