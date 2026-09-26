(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_plub_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_170a59f05beb.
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
Lemma vd_plub_idem :
  forall p, plub p p = p.
Proof.
  intros p; destruct p; simpl;
  repeat match goal with
  | |- context[ident_eq ?x ?x] => destruct (ident_eq x x); [|contradiction]
  | |- context[Ptrofs.eq_dec ?x ?x] => destruct (Ptrofs.eq_dec x x); [|contradiction]
  end; reflexivity.
Qed.

End CoqLoad_170a59f05beb.
