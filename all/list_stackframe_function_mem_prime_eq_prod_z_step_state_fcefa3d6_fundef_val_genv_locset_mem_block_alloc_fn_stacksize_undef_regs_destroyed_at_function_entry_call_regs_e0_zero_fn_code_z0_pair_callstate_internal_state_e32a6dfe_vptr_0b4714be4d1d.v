(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_function_internal_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b4714be4d1d.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_function_internal_intro :
  forall (ge : Linear.genv) s f rs m rs' m' stk,
    Mem.alloc m 0 (Linear.fn_stacksize f) = (m', stk) ->
    rs' = undef_regs destroyed_at_function_entry (call_regs rs) ->
    Linear.step ge (Linear.Callstate s (Internal f) rs m) E0
      (Linear.State s f (Vptr stk Ptrofs.zero) (Linear.fn_code f) rs' m').
Proof.
  intros. econstructor; eauto.
Qed.

End CoqLoad_0b4714be4d1d.
