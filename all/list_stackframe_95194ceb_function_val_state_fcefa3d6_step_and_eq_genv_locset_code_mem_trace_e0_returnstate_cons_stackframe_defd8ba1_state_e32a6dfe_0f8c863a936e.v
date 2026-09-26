(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_returnstate_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f8c863a936e.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_returnstate_cons_inv :
  forall (ge : Linear.genv) s f sp rs0 c rs m t st',
    Linear.step ge
      (Linear.Returnstate (Linear.Stackframe f sp rs0 c :: s) rs m) t st' ->
    t = E0 /\
    st' = Linear.State s f sp c rs m.
Proof.
  intros ge s f sp rs0 c rs m t st' H.
  inversion H; subst.
  split; reflexivity.
Qed.

End CoqLoad_0f8c863a936e.
