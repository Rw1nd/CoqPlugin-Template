(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_initial_state_not_final
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1167257e62a0.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_initial_state_not_final:
  forall p st r,
    initial_state p st ->
    ~ final_state st r.
Proof.
  intros p st r Hinit Hfin.
  inversion Hinit; subst.
  inversion Hfin.
Qed.

End CoqLoad_1167257e62a0.
