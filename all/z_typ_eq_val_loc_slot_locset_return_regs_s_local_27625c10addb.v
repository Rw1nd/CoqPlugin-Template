(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_return_regs_local
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_27625c10addb.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_return_regs_local:
  forall caller callee ofs ty,
    return_regs caller callee (S Local ofs ty) = caller (S Local ofs ty).
Proof.
  reflexivity.
Qed.

End CoqLoad_27625c10addb.
