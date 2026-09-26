(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_analyze_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53ab349694fb.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_analyze_eq :
  forall rm f,
    analyze rm f =
    let lu := Liveness.last_uses f in
    let entry :=
      VA.State (einit_regs f.(fn_params) f.(fn_sig).(sig_args)) mfunction_entry
    in
    match
      DS.fixpoint f.(fn_code) successors_instr (transfer' f lu rm)
        f.(fn_entrypoint) entry
    with
    | None => PMap.init (VA.State AE.top mtop)
    | Some res => res
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_53ab349694fb.
