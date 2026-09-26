(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmatch_club_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a4012c0017f.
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

Lemma vd_club_commutative :
  forall x y, club x y = club y x.
Proof.
  intros x y; destruct x; destruct y; simpl; try reflexivity;
  destruct b; destruct b0; reflexivity.
Qed.

Lemma vd_cmatch_club_left :
  forall ob x y, cmatch ob x -> cmatch ob (club x y).
Proof.
  intros ob x y H.
  destruct x; destruct y; inversion H; subst; simpl;
  try constructor;
  destruct b; destruct b0; constructor.
Qed.


(* Extracted target lemma. *)
Lemma vd_cmatch_club_right :
  forall ob x y, cmatch ob y -> cmatch ob (club x y).
Proof.
  intros ob x y H.
  rewrite vd_club_commutative.
  apply vd_cmatch_club_left.
  exact H.
Qed.

End CoqLoad_4a4012c0017f.
