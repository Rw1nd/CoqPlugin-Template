(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9230ae8101dc.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_app:
  forall rl1 rl2 rs,
    undef_regs (rl1 ++ rl2) rs = undef_regs rl1 (undef_regs rl2 rs).
Proof.
  induction rl1 as [|r rl1 IH]; intros rl2 rs; simpl.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

End CoqLoad_9230ae8101dc.
