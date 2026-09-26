(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lcall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a13a6a60a9e.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lcall_inv :
  forall (ge : Linear.genv) s f sp sig ros b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Lcall sig ros :: b) rs m)
      t st' ->
    exists f',
      Linear.find_function ge ros rs = Some f' /\
      sig = Linear.funsig f' /\
      t = E0 /\
      st' = Linear.Callstate (Linear.Stackframe f sp rs b :: s) f' rs m.
Proof.
  intros ge s f sp sig ros b rs m t st' H.
  inversion H; subst; try discriminate.
  eexists.
  repeat split; eauto.
Qed.

End CoqLoad_9a13a6a60a9e.
