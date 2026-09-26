(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lcall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c58e1ef1b8f5.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lcall_inv:
  forall ge s f sp sig ros bb rs m t st,
    step ge (Block s f sp (Lcall sig ros :: bb) rs m) t st ->
    exists fd,
      find_function ge ros rs = Some fd /\
      funsig fd = sig /\
      t = E0 /\
      st = Callstate (Stackframe f sp rs bb :: s) fd rs m.
Proof.
  intros ge s f sp sig ros bb rs m t st H.
  inversion H; subst; try discriminate.
  exists fd.
  repeat split; auto.
Qed.

End CoqLoad_c58e1ef1b8f5.
