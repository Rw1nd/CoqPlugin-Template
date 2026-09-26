(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_return_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7a1c15730cf2.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_return_inv:
  forall ge f sp rs1 bb s rs m t st,
    step ge (Returnstate (Stackframe f sp rs1 bb :: s) rs m) t st ->
    t = E0 /\
    st = Block s f sp bb rs m.
Proof.
  intros ge f sp rs1 bb s rs m t st H.
  inversion H; subst; try discriminate.
  split; auto.
Qed.

End CoqLoad_7a1c15730cf2.
