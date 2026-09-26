(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_caller_save_regs_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_584e1b91bae3.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_caller_save_regs_outgoing:
  forall ls ofs ty,
    undef_caller_save_regs ls (S Outgoing ofs ty) = Vundef.
Proof.
  reflexivity.
Qed.

End CoqLoad_584e1b91bae3.
