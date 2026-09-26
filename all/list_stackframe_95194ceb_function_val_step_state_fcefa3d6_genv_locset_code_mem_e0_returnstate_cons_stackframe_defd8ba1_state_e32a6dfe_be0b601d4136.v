(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_exec_return_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_be0b601d4136.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_exec_return_intro :
  forall (ge : Linear.genv) s f sp rs0 c rs m,
    Linear.step ge
      (Linear.Returnstate (Linear.Stackframe f sp rs0 c :: s) rs m) E0
      (Linear.State s f sp c rs m).
Proof.
  intros. constructor.
Qed.

End CoqLoad_be0b601d4136.
