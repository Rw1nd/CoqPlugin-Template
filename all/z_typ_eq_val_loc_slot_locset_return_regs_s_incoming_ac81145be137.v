(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_return_regs_incoming
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac81145be137.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_return_regs_incoming:
  forall caller callee ofs ty,
    return_regs caller callee (S Incoming ofs ty) = caller (S Incoming ofs ty).
Proof.
  reflexivity.
Qed.

End CoqLoad_ac81145be137.
