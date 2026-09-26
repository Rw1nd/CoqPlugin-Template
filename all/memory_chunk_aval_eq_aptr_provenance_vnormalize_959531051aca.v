(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_provenance_vnormalize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_959531051aca.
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
Lemma vd_provenance_vnormalize :
  forall chunk v, provenance (vnormalize chunk v) = provenance v.
Proof.
  intros chunk v.
  destruct chunk; destruct v; simpl;
  repeat match goal with
  | |- context[if ?c then _ else _] => destruct c; simpl
  end; reflexivity.
Qed.

End CoqLoad_959531051aca.
