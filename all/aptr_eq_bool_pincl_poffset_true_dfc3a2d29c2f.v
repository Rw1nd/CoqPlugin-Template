(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_pincl_poffset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dfc3a2d29c2f.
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
Lemma vd_pincl_poffset :
  forall p, pincl p (poffset p) = true.
Proof.
  intros p; destruct p; simpl; try reflexivity;
  repeat match goal with
  | |- context[peq ?x ?x] => destruct (peq x x); [|contradiction]
  end; reflexivity.
Qed.

End CoqLoad_dfc3a2d29c2f.
