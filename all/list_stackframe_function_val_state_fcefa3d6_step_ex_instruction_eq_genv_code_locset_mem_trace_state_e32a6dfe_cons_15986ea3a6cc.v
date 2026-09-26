(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_State_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15986ea3a6cc.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.

Lemma Linear_step_state_nil_inv :
  forall (ge : Linear.genv) s f sp rs m t st',
    ~ Linear.step ge (Linear.State s f sp nil rs m) t st'.
Proof.
  intros ge s f sp rs m t st' H.
  inversion H.
Qed.


(* Extracted target lemma. *)
Lemma Linear_step_State_nonempty :
  forall (ge : Linear.genv) s f sp c rs m t st',
    Linear.step ge (Linear.State s f sp c rs m) t st' ->
    exists i, exists b, c = i :: b.
Proof.
  intros ge s f sp c rs m t st' H.
  destruct c as [|i b].
  - exfalso. eapply Linear_step_state_nil_inv; eauto.
  - eauto.
Qed.

End CoqLoad_15986ea3a6cc.
