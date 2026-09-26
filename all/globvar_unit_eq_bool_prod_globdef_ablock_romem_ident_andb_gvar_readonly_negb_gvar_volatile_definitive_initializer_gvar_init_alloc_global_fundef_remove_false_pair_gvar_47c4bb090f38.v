(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_alloc_global_var_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47c4bb090f38.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_alloc_global_var_false :
  forall rm id v,
    (v.(gvar_readonly) && negb v.(gvar_volatile) &&
     definitive_initializer v.(gvar_init)) = false ->
    alloc_global rm (id, Gvar v) = PTree.remove id rm.
Proof.
  intros. unfold alloc_global. rewrite H. reflexivity.
Qed.

End CoqLoad_47c4bb090f38.
