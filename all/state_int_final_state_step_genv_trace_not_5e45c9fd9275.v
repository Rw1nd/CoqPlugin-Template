(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_final_state_stuck
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e45c9fd9275.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.

Lemma ltl_no_step_from_final_returnstate:
  forall ge rs m t st,
    ~ step ge (Returnstate nil rs m) t st.
Proof.
  intros ge rs m t st H.
  inversion H.
Qed.


(* Extracted target lemma. *)
Lemma ltl_final_state_stuck:
  forall ge st r t st',
    final_state st r ->
    ~ step ge st t st'.
Proof.
  intros ge st r t st' Hfin.
  inversion Hfin; subst.
  apply ltl_no_step_from_final_returnstate.
Qed.

End CoqLoad_5e45c9fd9275.
