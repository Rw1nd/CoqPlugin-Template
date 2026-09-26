(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lbranch_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b72c4bcfe9fb.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lbranch_inv:
  forall ge s f sp pc bb rs m t st,
    step ge (Block s f sp (Lbranch pc :: bb) rs m) t st ->
    t = E0 /\
    st = State s f sp pc rs m.
Proof.
  intros ge s f sp pc bb rs m t st H.
  inversion H; subst; try discriminate.
  split; auto.
Qed.

End CoqLoad_b72c4bcfe9fb.
