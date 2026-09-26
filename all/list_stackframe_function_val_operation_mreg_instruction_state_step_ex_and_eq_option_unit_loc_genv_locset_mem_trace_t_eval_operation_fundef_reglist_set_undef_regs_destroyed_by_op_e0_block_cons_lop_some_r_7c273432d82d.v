(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7c273432d82d.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lop_inv:
  forall ge s f sp op args res bb rs m t st,
    step ge (Block s f sp (Lop op args res :: bb) rs m) t st ->
    exists v rs1,
      eval_operation ge sp op (reglist rs args) m = Some v /\
      rs1 = Locmap.set (R res) v (undef_regs (destroyed_by_op op) rs) /\
      t = E0 /\
      st = Block s f sp bb rs1 m.
Proof.
  intros ge s f sp op args res bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_7c273432d82d.
