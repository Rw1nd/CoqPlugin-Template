(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_alloc_global_get_same_var_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f04d0630d78.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_alloc_global_get_same_var_true :
  forall rm id v,
    (v.(gvar_readonly) && negb v.(gvar_volatile) &&
     definitive_initializer v.(gvar_init)) = true ->
    (alloc_global rm (id, Gvar v)) ! id =
    Some (store_init_data_list (ablock_init Pbot) 0 v.(gvar_init)).
Proof.
  intros. unfold alloc_global. simpl. rewrite H. apply PTree.gss.
Qed.

End CoqLoad_8f04d0630d78.
