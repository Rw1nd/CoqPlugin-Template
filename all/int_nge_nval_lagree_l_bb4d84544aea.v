(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_lagree_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bb4d84544aea.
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
Lemma need_lagree_monotone:
  forall (p q m1 m2 : int64),
    NeedDomain.nge (NeedDomain.L m1) (NeedDomain.L m2) ->
    NeedDomain.lagree p q m1 ->
    NeedDomain.lagree p q m2.
Proof.
  intros p q m1 m2 Hge Hag.
  inversion Hge; subst; clear Hge; try contradiction.
  intros i Hi Hb.
  apply Hag; auto.
Qed.

End CoqLoad_bb4d84544aea.
