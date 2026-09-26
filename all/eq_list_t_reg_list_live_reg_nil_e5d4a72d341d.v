(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_reg_list_live_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e5d4a72d341d.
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
Lemma derived_reg_list_live_nil:
  forall lv,
    reg_list_live nil lv = lv.
Proof.
  reflexivity.
Qed.

End CoqLoad_e5d4a72d341d.
