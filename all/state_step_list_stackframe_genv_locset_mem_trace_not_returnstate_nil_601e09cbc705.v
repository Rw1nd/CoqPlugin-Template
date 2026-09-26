(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_returnstate_nil_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_601e09cbc705.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_returnstate_nil_inv :
  forall (ge : Linear.genv) rs m t st',
    ~ Linear.step ge (Linear.Returnstate nil rs m) t st'.
Proof.
  intros ge rs m t st' H.
  inversion H.
Qed.

End CoqLoad_601e09cbc705.
