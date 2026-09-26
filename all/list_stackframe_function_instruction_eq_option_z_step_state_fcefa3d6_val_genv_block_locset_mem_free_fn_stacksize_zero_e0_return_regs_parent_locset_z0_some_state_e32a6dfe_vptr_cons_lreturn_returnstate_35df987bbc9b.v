(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lreturn_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35df987bbc9b.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lreturn_intro :
  forall (ge : Linear.genv) s f stk b rs m m',
    Mem.free m stk 0 (Linear.fn_stacksize f) = Some m' ->
    Linear.step ge
      (Linear.State s f (Vptr stk Ptrofs.zero) (Linear.Lreturn :: b) rs m) E0
      (Linear.Returnstate s (return_regs (Linear.parent_locset s) rs) m').
Proof.
  intros. econstructor; eauto.
Qed.

End CoqLoad_35df987bbc9b.
