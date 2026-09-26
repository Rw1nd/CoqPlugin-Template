(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_analyze_fixpoint_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90a785507f6d.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_analyze_fixpoint_none :
  forall rm f,
    DS.fixpoint f.(fn_code) successors_instr
      (transfer' f (Liveness.last_uses f) rm)
      f.(fn_entrypoint)
      (VA.State (einit_regs f.(fn_params) f.(fn_sig).(sig_args))
         mfunction_entry) = None ->
    analyze rm f = PMap.init (VA.State AE.top mtop).
Proof.
  intros. unfold analyze. simpl. rewrite H. reflexivity.
Qed.

End CoqLoad_90a785507f6d.
