(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_final_state_deterministic
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b4a31848c177.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_final_state_deterministic :
  forall s r1 r2,
    Linear.final_state s r1 ->
    Linear.final_state s r2 ->
    r1 = r2.
Proof.
  intros s r1 r2 H1 H2.
  inversion H1; inversion H2; subst; congruence.
Qed.

End CoqLoad_b4a31848c177.
