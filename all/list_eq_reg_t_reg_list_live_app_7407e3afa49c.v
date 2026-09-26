(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_reg_list_live_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7407e3afa49c.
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
Lemma derived_reg_list_live_app:
  forall rl1 rl2 lv,
    reg_list_live (rl1 ++ rl2) lv = reg_list_live rl2 (reg_list_live rl1 lv).
Proof.
  induction rl1 as [| r rl1 IH]; intros rl2 lv; simpl.
  - reflexivity.
  - rewrite (IH rl2 (reg_live r lv)). reflexivity.
Qed.

End CoqLoad_7407e3afa49c.
