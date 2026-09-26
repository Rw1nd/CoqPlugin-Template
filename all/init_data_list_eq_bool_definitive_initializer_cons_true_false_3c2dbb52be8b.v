(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_definitive_initializer_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c2dbb52be8b.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_definitive_initializer_cons :
  forall id tl,
    definitive_initializer (id :: tl) =
    match id, tl with
    | Init_space _, nil => false
    | _, _ => true
    end.
Proof.
  destruct id; destruct tl; reflexivity.
Qed.

End CoqLoad_3c2dbb52be8b.
