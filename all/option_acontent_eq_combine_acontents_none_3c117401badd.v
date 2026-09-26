(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_combine_acontents_none_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c117401badd.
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
Lemma vd_combine_acontents_none_r :
  forall c, combine_acontents c None = None.
Proof.
  unfold combine_acontents.
  intros c.
  destruct c as [a|]; simpl.
  - destruct a; reflexivity.
  - reflexivity.
Qed.

End CoqLoad_3c117401badd.
