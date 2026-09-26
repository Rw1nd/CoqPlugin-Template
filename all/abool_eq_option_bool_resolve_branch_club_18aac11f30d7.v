(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_resolve_branch_club_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_18aac11f30d7.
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

Lemma vd_club_idem :
  forall x, club x x = x.
Proof.
  intros x; destruct x; simpl; try reflexivity; destruct b; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vd_resolve_branch_club_idem :
  forall ab, resolve_branch (club ab ab) = resolve_branch ab.
Proof.
  intro ab.
  rewrite vd_club_idem.
  reflexivity.
Qed.

End CoqLoad_18aac11f30d7.
