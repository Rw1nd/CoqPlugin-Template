(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_def_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_491133123c25.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.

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


(* Extracted target lemma. *)
Lemma derived_last_uses_at_def_in:
  forall live pc i r,
    instr_defs i = Some r ->
    Regset.mem r (live !! pc) = false ->
    List.In r (last_uses_at live pc i).
Proof.
  intros live pc i r Hdef Hmem.
  rewrite (derived_last_uses_at_def_dead live pc i r Hdef Hmem).
  simpl.
  auto.
Qed.

End CoqLoad_491133123c25.
