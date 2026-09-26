(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_eval_static_builtin_function_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15ad8388511e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_eval_static_builtin_function_eq :
  forall ae am rm bf args,
    eval_static_builtin_function ae am rm bf args =
    match
      builtin_function_sem bf
        (map val_of_aval (map (abuiltin_arg ae am rm) args))
    with
    | Some v => aval_of_val v
    | None => None
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_15ad8388511e.
