(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_006b5f0fa810.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_cons:
  forall r rl rs,
    undef_regs (r :: rl) rs = Locmap.set (R r) Vundef (undef_regs rl rs).
Proof.
  reflexivity.
Qed.

End CoqLoad_006b5f0fa810.
