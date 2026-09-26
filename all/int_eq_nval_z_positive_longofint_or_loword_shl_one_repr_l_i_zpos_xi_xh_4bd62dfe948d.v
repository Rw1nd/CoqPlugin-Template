(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_longofint_long
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4bd62dfe948d.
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
Lemma need_longofint_long:
  forall (m : int64),
    NeedDomain.longofint (NeedDomain.L m) =
    NeedDomain.I (Int.or (Int64.loword m) (Int.shl Int.one (Int.repr 31))).
Proof.
  intros m.
  reflexivity.
Qed.

End CoqLoad_4bd62dfe948d.
