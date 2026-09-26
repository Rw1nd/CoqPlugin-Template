(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_final_state_returnstate
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f72b362c65b.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_final_state_returnstate :
  forall s r,
    Linear.final_state s r ->
    exists rs, exists m, s = Linear.Returnstate nil rs m.
Proof.
  intros s r H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_6f72b362c65b.
