(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_regset_mem_true_mono
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9c958441eb9d.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.


(* Extracted target lemma. *)
Lemma derived_regset_mem_true_mono:
  forall r s1 s2,
    Regset.Subset s1 s2 ->
    Regset.mem r s1 = true ->
    Regset.mem r s2 = true.
Proof.
  intros r s1 s2 Hsub Hmem.
  apply Regset.mem_1.
  apply Hsub.
  apply Regset.mem_2.
  exact Hmem.
Qed.

End CoqLoad_9c958441eb9d.
