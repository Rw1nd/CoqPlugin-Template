(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_initial_mem_match_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_69b5f85c6be5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_initial_mem_match_inv :
  forall bc m g id b v,
    initial_mem_match bc m g ->
    Genv.find_symbol g id = Some b ->
    Genv.find_var_info g b = Some v ->
    v.(gvar_volatile) = false ->
    v.(gvar_readonly) = true ->
    bmatch bc m b (store_init_data_list (ablock_init Pbot) 0 v.(gvar_init)).
Proof.
  intros. unfold initial_mem_match in H. eauto.
Qed.

End CoqLoad_69b5f85c6be5.
