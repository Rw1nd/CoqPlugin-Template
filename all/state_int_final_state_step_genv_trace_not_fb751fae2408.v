(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_final_state_nostep
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb751fae2408.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_final_state_nostep :
  forall (ge : Linear.genv) s r t s',
    Linear.final_state s r ->
    ~ Linear.step ge s t s'.
Proof.
  intros ge s r t s' Hfinal Hstep.
  inversion Hfinal; subst.
  inversion Hstep.
Qed.

End CoqLoad_fb751fae2408.
