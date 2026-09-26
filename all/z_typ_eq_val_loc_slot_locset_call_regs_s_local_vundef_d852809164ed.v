(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_call_regs_local
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d852809164ed.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_call_regs_local:
  forall caller ofs ty,
    call_regs caller (S Local ofs ty) = Vundef.
Proof.
  reflexivity.
Qed.

End CoqLoad_d852809164ed.
