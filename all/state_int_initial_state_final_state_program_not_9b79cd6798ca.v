(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_initial_state_not_final
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b79cd6798ca.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_initial_state_not_final :
  forall p s r,
    Linear.initial_state p s ->
    ~ Linear.final_state s r.
Proof.
  intros p s r Hinit Hfinal.
  inversion Hinit; subst.
  inversion Hfinal; subst.
Qed.

End CoqLoad_9b79cd6798ca.
