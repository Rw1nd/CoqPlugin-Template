(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer'_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ff9d1a5b2be0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer'_eq :
  forall f lastuses rm pc before,
    transfer' f lastuses rm pc before =
    match before with
    | VA.Bot => VA.Bot
    | VA.State ae am =>
        match transfer f rm pc ae am with
        | VA.Bot => VA.Bot
        | VA.State ae' am' =>
            let ae'' :=
              match lastuses ! pc with
              | None => ae'
              | Some regs => eforget regs ae'
              end in
            VA.State ae'' am'
        end
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_ff9d1a5b2be0.
