(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_no_step_from_final_returnstate
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6cd0c3055fa5.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_no_step_from_final_returnstate:
  forall ge rs m t st,
    ~ step ge (Returnstate nil rs m) t st.
Proof.
  intros ge rs m t st H.
  inversion H.
Qed.

End CoqLoad_6cd0c3055fa5.
