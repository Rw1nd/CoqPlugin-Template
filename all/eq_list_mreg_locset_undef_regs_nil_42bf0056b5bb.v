(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_42bf0056b5bb.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_nil:
  forall rs,
    undef_regs nil rs = rs.
Proof.
  reflexivity.
Qed.

End CoqLoad_42bf0056b5bb.
