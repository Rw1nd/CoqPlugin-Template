(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_rolml_redundant_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f7f68f413c79.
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
Lemma need_rolml_redundant_zero:
  forall (x : NeedDomain.nval) (mask : int64),
    NeedDomain.rolml_redundant x Int.zero mask =
    NeedDomain.andlimm_redundant x mask.
Proof.
  intros x mask.
  unfold NeedDomain.rolml_redundant.
  destruct (Int.eq_dec Int.zero Int.zero); simpl; auto.
  contradiction.
Qed.

End CoqLoad_f7f68f413c79.
