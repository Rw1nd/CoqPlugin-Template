(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_pge_poffset
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_126914a46062.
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
Lemma vd_pge_poffset :
  forall p, pge (poffset p) p.
Proof.
  intros p; destruct p; simpl; constructor.
Qed.

End CoqLoad_126914a46062.
