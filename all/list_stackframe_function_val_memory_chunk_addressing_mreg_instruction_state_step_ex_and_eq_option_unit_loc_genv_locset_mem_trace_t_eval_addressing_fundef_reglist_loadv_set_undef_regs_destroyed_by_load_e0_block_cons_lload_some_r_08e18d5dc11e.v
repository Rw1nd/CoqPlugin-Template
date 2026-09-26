(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lload_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_08e18d5dc11e.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lload_inv:
  forall ge s f sp chunk addr args dst bb rs m t st,
    step ge (Block s f sp (Lload chunk addr args dst :: bb) rs m) t st ->
    exists a v rs1,
      eval_addressing ge sp addr (reglist rs args) = Some a /\
      Mem.loadv chunk m a = Some v /\
      rs1 = Locmap.set (R dst) v (undef_regs (destroyed_by_load chunk addr) rs) /\
      t = E0 /\
      st = Block s f sp bb rs1 m.
Proof.
  intros ge s f sp chunk addr args dst bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_08e18d5dc11e.
