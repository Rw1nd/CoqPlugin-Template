(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_analyze_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d41793d876af.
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
Lemma derived_last_uses_analyze_none:
  forall f,
    analyze f = None ->
    last_uses f = PTree.empty (list reg).
Proof.
  intros f H.
  unfold last_uses.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d41793d876af.
