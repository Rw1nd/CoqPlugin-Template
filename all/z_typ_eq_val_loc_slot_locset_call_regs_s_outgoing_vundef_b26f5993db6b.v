(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_call_regs_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b26f5993db6b.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_call_regs_outgoing:
  forall caller ofs ty,
    call_regs caller (S Outgoing ofs ty) = Vundef.
Proof.
  reflexivity.
Qed.

End CoqLoad_b26f5993db6b.
