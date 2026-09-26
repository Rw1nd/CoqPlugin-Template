(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lgoto_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4337d7041806.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lgoto_intro :
  forall (ge : Linear.genv) s f sp lbl b rs m b',
    Linear.find_label lbl (Linear.fn_code f) = Some b' ->
    Linear.step ge
      (Linear.State s f sp (Linear.Lgoto lbl :: b) rs m) E0
      (Linear.State s f sp b' rs m).
Proof.
  intros. econstructor; eauto.
Qed.

End CoqLoad_4337d7041806.
