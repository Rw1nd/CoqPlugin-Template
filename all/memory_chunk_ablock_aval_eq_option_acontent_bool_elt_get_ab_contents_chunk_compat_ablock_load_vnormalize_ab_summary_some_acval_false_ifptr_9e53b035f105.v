(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_ablock_load_Some_incompat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e53b035f105.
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
Lemma vd_ablock_load_Some_incompat :
  forall chunk ab i chunk' av,
    ZTree.get i (ab_contents ab) = Some (ACval chunk' av) ->
    chunk_compat chunk chunk' = false ->
    ablock_load chunk ab i = vnormalize chunk (Ifptr (ab_summary ab)).
Proof.
  intros chunk ab i chunk' av Hget Hcompat.
  unfold ablock_load.
  rewrite Hget.
  rewrite Hcompat.
  reflexivity.
Qed.

End CoqLoad_9e53b035f105.
