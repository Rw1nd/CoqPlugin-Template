(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lcond_false_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81e54b5606c4.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lcond_false_intro :
  forall (ge : Linear.genv) s f sp cond args lbl b rs m rs',
    eval_condition cond (reglist rs args) m = Some false ->
    rs' = undef_regs (destroyed_by_cond cond) rs ->
    Linear.step ge
      (Linear.State s f sp (Linear.Lcond cond args lbl :: b) rs m) E0
      (Linear.State s f sp b rs' m).
Proof.
  intros ge s f sp cond args lbl b rs m rs' Hcond Hundef.
  econstructor 12.
  - exact Hcond.
  - exact Hundef.
Qed.

End CoqLoad_81e54b5606c4.
