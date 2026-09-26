(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_nge_bottom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da06ff23cc9b.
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
Lemma need_nge_bottom:
  forall (x : NeedDomain.nval),
    NeedDomain.nge x NeedDomain.Nothing.
Proof.
  intro x.
  apply NeedDomain.nge_all.
Qed.

End CoqLoad_da06ff23cc9b.
