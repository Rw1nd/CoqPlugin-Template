(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_vagree_all_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47eb97ee4328.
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
Lemma need_vagree_all_iff:
  forall (v w : val),
    NeedDomain.vagree v w NeedDomain.All <-> Val.lessdef v w.
Proof.
  intros v w.
  simpl.
  tauto.
Qed.

End CoqLoad_47eb97ee4328.
