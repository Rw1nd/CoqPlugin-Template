(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_no_def
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3bd2579534d5.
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
Lemma derived_last_uses_at_no_def:
  forall live pc i,
    instr_defs i = None ->
    last_uses_at live pc i =
      List.filter (fun r => negb (Regset.mem r (live !! pc))) (instr_uses i).
Proof.
  intros live pc i H.
  unfold last_uses_at.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_3bd2579534d5.
