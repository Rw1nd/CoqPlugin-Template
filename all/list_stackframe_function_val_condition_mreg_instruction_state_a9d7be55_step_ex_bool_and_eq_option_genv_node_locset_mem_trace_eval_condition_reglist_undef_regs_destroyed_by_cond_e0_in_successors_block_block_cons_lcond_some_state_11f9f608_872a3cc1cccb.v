(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lcond_successor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_872a3cc1cccb.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lcond_successor:
  forall ge s f sp cond args pc1 pc2 bb rs m t st,
    step ge (Block s f sp (Lcond cond args pc1 pc2 :: bb) rs m) t st ->
    exists b rs1,
      eval_condition cond (reglist rs args) m = Some b /\
      rs1 = undef_regs (destroyed_by_cond cond) rs /\
      t = E0 /\
      st = State s f sp (if b then pc1 else pc2) rs1 m /\
      In (if b then pc1 else pc2)
         (successors_block (Lcond cond args pc1 pc2 :: bb)).
Proof.
  intros ge s f sp cond args pc1 pc2 bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists; eexists.
  repeat split; eauto.
  simpl.
  destruct b; simpl; auto.
Qed.

End CoqLoad_872a3cc1cccb.
