(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_returnstate_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_277f7252e283.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_returnstate_inv :
  forall (ge : Linear.genv) stk rs m t st',
    Linear.step ge (Linear.Returnstate stk rs m) t st' ->
    exists f, exists sp, exists rs0, exists c, exists s,
      stk = Linear.Stackframe f sp rs0 c :: s /\
      t = E0 /\
      st' = Linear.State s f sp c rs m.
Proof.
  intros ge stk rs m t st' H.
  inversion H; subst.
  eexists; eexists; eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_277f7252e283.
