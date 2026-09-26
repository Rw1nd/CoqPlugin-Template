(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_get_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_506f6bda2912.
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
Lemma derived_last_uses_get_none:
  forall f pc,
    analyze f = None ->
    (last_uses f) ! pc = None.
Proof.
  intros f pc H.
  unfold last_uses.
  rewrite H.
  rewrite PTree.gempty.
  reflexivity.
Qed.

End CoqLoad_506f6bda2912.
