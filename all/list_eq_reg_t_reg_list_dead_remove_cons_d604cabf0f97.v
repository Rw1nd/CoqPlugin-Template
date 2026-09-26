(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_reg_list_dead_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d604cabf0f97.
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
Lemma derived_reg_list_dead_cons:
  forall r rl lv,
    reg_list_dead (r :: rl) lv = reg_list_dead rl (reg_dead r lv).
Proof.
  reflexivity.
Qed.

End CoqLoad_d604cabf0f97.
