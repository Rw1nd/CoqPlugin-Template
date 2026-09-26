(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_caller_save_regs_reg_callee_save
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_520aa08bd972.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_caller_save_regs_reg_callee_save:
  forall ls r,
    is_callee_save r = true ->
    undef_caller_save_regs ls (R r) = ls (R r).
Proof.
  intros ls r H.
  unfold undef_caller_save_regs.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_520aa08bd972.
