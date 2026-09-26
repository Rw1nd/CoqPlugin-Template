(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_caller_save_regs_reg_caller_save
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bea4839ab5a7.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_caller_save_regs_reg_caller_save:
  forall ls r,
    is_callee_save r = false ->
    undef_caller_save_regs ls (R r) = Vundef.
Proof.
  intros ls r H.
  unfold undef_caller_save_regs.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_bea4839ab5a7.
