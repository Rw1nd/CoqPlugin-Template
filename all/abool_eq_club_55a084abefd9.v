(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_club_commutative
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_55a084abefd9.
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
Lemma vd_club_commutative :
  forall x y, club x y = club y x.
Proof.
  intros x y; destruct x; destruct y; simpl; try reflexivity;
  destruct b; destruct b0; reflexivity.
Qed.

End CoqLoad_55a084abefd9.
