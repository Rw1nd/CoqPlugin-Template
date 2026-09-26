(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lsetstack_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa109f76caa2.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lsetstack_inv :
  forall (ge : Linear.genv) s f sp src sl ofs ty b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Lsetstack src sl ofs ty :: b) rs m)
      t st' ->
    exists rs',
      t = E0 /\
      rs' =
      Locmap.set (Locations.S sl ofs ty) (rs (Locations.R src))
        (undef_regs (destroyed_by_setstack ty) rs) /\
      st' = Linear.State s f sp b rs' m.
Proof.
  intros ge s f sp src sl ofs ty b rs m t st' H.
  inversion H; subst; try discriminate.
  eexists. repeat split; eauto.
Qed.

End CoqLoad_aa109f76caa2.
