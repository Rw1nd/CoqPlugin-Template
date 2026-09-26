(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0c06271a5c6.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lop_inv :
  forall (ge : Linear.genv) s f sp op args res b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Lop op args res :: b) rs m)
      t st' ->
    exists v, exists rs',
      eval_operation ge sp op (reglist rs args) m = Some v /\
      rs' = Locmap.set (Locations.R res) v
              (undef_regs (destroyed_by_op op) rs) /\
      t = E0 /\
      st' = Linear.State s f sp b rs' m.
Proof.
  intros ge s f sp op args res b rs m t st' H.
  inversion H; subst; try discriminate.
  eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_c0c06271a5c6.
