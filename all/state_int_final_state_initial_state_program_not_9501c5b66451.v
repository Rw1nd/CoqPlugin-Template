(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_final_state_not_initial
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9501c5b66451.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_final_state_not_initial:
  forall p st r,
    final_state st r ->
    ~ initial_state p st.
Proof.
  intros p st r Hfin Hinit.
  inversion Hfin; subst.
  inversion Hinit.
Qed.

End CoqLoad_9501c5b66451.
