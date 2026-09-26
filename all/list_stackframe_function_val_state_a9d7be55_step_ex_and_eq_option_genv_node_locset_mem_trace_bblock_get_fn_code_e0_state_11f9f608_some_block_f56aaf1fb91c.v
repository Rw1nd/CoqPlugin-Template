(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_from_State_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f56aaf1fb91c.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_from_State_inv:
  forall ge s f sp pc rs m t st,
    step ge (State s f sp pc rs m) t st ->
    exists bb,
      (fn_code f) ! pc = Some bb /\
      t = E0 /\
      st = Block s f sp bb rs m.
Proof.
  intros ge s f sp pc rs m t st H.
  inversion H; subst; try discriminate.
  exists bb.
  repeat split; auto.
Qed.

End CoqLoad_f56aaf1fb91c.
