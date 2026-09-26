(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmpf_bool_F_F
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5cd366704749.
From Coq Require Import FunInd Zwf.

From compcert Require Import Coqlib Maps Zbits Integers Floats Lattice.

From compcert Require Import Compopts AST.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers RTL.

From compcert Require Import Conventions1.

Require Import Lia.

From compcert Require Import ValueDomain.

Import AVal.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma vd_cmpf_bool_F_F :
  forall c f g, cmpf_bool c (F f) (F g) = Just (Float.cmp c f g).
Proof.
  reflexivity.
Qed.

End CoqLoad_5cd366704749.
