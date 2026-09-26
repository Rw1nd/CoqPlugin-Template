(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmatch_club_left
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f14991fa58d.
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
Lemma vd_cmatch_club_left :
  forall ob x y, cmatch ob x -> cmatch ob (club x y).
Proof.
  intros ob x y H.
  destruct x; destruct y; inversion H; subst; simpl;
  try constructor;
  destruct b; destruct b0; constructor.
Qed.

End CoqLoad_5f14991fa58d.
