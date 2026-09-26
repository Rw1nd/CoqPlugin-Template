(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_ablock_load_None
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_46da60e7a725.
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
Lemma vd_ablock_load_None :
  forall chunk ab i,
    ZTree.get i (ab_contents ab) = None ->
    ablock_load chunk ab i = vnormalize chunk (Ifptr (ab_summary ab)).
Proof.
  intros chunk ab i H.
  unfold ablock_load.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_46da60e7a725.
