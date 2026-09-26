(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2499330680a7.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_stack:
  forall rl rs sl ofs ty,
    undef_regs rl rs (S sl ofs ty) = rs (S sl ofs ty).
Proof.
  induction rl as [|a rl IH]; simpl; intros rs sl ofs ty.
  - reflexivity.
  - rewrite Locmap.gso.
    + apply IH.
    + exact I.
Qed.

End CoqLoad_2499330680a7.
