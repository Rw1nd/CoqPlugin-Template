(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lreturn_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5070c7b43bfe.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lreturn_inv :
  forall (ge : Linear.genv) s f sp b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Lreturn :: b) rs m)
      t st' ->
    exists stk, exists m',
      sp = Vptr stk Ptrofs.zero /\
      Mem.free m stk 0 (Linear.fn_stacksize f) = Some m' /\
      t = E0 /\
      st' =
      Linear.Returnstate s (return_regs (Linear.parent_locset s) rs) m'.
Proof.
  intros ge s f sp b rs m t st' H.
  inversion H; subst; try discriminate.
  eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_5070c7b43bfe.
