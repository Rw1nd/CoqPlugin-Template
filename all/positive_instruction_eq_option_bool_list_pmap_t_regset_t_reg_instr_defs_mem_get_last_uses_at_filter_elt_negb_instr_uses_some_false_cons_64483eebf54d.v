(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_def_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64483eebf54d.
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
Lemma derived_last_uses_at_def_dead:
  forall live pc i r,
    instr_defs i = Some r ->
    Regset.mem r (live !! pc) = false ->
    last_uses_at live pc i =
      r :: List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i).
Proof.
  intros live pc i r Hdef Hmem.
  unfold last_uses_at.
  rewrite Hdef.
  rewrite Hmem.
  reflexivity.
Qed.

End CoqLoad_64483eebf54d.
