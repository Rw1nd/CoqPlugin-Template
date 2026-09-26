(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_not_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_14153357a43e.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_not_in:
  forall rl rs r,
    ~ In r rl ->
    undef_regs rl rs (R r) = rs (R r).
Proof.
  induction rl as [|a rl IH]; simpl; intros rs r Hnotin.
  - reflexivity.
  - rewrite Locmap.gso.
    + apply IH.
      intro Hin.
      apply Hnotin.
      right.
      exact Hin.
    + intro Heq.
      apply Hnotin.
      left.
      inversion Heq.
      reflexivity.
Qed.

End CoqLoad_14153357a43e.
