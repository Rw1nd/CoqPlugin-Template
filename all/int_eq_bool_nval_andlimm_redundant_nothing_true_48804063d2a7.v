(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_andlimm_redundant_nothing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_48804063d2a7.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import IntvSets.

From compcert Require Import AST.

From compcert Require Import Zbits.

From compcert Require Import Integers.

From compcert Require Import Floats.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Globalenvs.

From compcert Require Import Events.

From compcert Require Import Lattice.

From compcert Require Import Registers.

From compcert Require Import ValueDomain.

From compcert Require Import Op.

From compcert Require Import RTL.

From compcert Require Import NeedDomain.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma need_andlimm_redundant_nothing:
  forall (n : int64),
    NeedDomain.andlimm_redundant NeedDomain.Nothing n = true.
Proof.
  intros n.
  reflexivity.
Qed.

End CoqLoad_48804063d2a7.
