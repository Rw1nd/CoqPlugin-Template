(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_call_regs_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e3cb2f2961dc.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_call_regs_reg:
  forall caller r,
    call_regs caller (R r) = caller (R r).
Proof.
  reflexivity.
Qed.

End CoqLoad_e3cb2f2961dc.
