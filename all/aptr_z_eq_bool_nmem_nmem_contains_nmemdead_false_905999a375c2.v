(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_nmem_contains_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_905999a375c2.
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
Lemma need_nmem_contains_dead:
  forall (p : aptr) (sz : Z),
    NeedDomain.nmem_contains NeedDomain.NMemDead p sz = false.
Proof.
  intros p sz.
  reflexivity.
Qed.

End CoqLoad_905999a375c2.
