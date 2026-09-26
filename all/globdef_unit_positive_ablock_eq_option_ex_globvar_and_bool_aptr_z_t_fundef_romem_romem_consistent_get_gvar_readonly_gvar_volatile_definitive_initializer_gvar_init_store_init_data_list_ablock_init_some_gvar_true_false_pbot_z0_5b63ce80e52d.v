(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_romem_consistent_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b63ce80e52d.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_romem_consistent_inv :
  forall defmap rm id ab,
    romem_consistent defmap rm ->
    rm ! id = Some ab ->
    exists v,
      defmap ! id = Some (Gvar v) /\
      v.(gvar_readonly) = true /\
      v.(gvar_volatile) = false /\
      definitive_initializer v.(gvar_init) = true /\
      ab = store_init_data_list (ablock_init Pbot) 0 v.(gvar_init).
Proof.
  intros. unfold romem_consistent in H. eauto.
Qed.

End CoqLoad_5b63ce80e52d.
