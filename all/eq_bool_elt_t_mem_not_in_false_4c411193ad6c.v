(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_regset_mem_false_not_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4c411193ad6c.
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
Lemma derived_regset_mem_false_not_in:
  forall r s,
    Regset.mem r s = false ->
    ~ Regset.In r s.
Proof.
  intros r s Hmem Hin.
  apply Regset.mem_1 in Hin.
  rewrite Hmem in Hin.
  discriminate.
Qed.

End CoqLoad_4c411193ad6c.
