(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_state_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_80cec0ff1c62.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_state_nil_inv :
  forall (ge : Linear.genv) s f sp rs m t st',
    ~ Linear.step ge (Linear.State s f sp nil rs m) t st'.
Proof.
  intros ge s f sp rs m t st' H.
  inversion H.
Qed.

End CoqLoad_80cec0ff1c62.
