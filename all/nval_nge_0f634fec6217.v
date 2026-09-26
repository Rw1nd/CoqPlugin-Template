(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_nge_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f634fec6217.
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
Lemma need_nge_trans:
  forall (x y z : NeedDomain.nval),
    NeedDomain.nge x y ->
    NeedDomain.nge y z ->
    NeedDomain.nge x z.
Proof.
  intros x y z Hxy Hyz.
  destruct Hxy.
  - apply NeedDomain.nge_nothing.
  - inversion Hyz; subst.
    apply NeedDomain.nge_all.
  - inversion Hyz; subst.
    + apply NeedDomain.nge_all.
    + apply NeedDomain.nge_int.
      intros i Hi Hb.
      match goal with
      | H12 :
          forall i,
            0 <= i < Int.zwordsize ->
            Int.testbit ?m2 i = true -> Int.testbit ?m1 i = true,
        H23 :
          forall i,
            0 <= i < Int.zwordsize ->
            Int.testbit ?m3 i = true -> Int.testbit ?m2 i = true
        |- _ =>
          apply H12; auto; apply H23; auto
      end.
  - inversion Hyz; subst.
    + apply NeedDomain.nge_all.
    + apply NeedDomain.nge_long.
      intros i Hi Hb.
      match goal with
      | H12 :
          forall i,
            0 <= i < Int64.zwordsize ->
            Int64.testbit ?m2 i = true -> Int64.testbit ?m1 i = true,
        H23 :
          forall i,
            0 <= i < Int64.zwordsize ->
            Int64.testbit ?m3 i = true -> Int64.testbit ?m2 i = true
        |- _ =>
          apply H12; auto; apply H23; auto
      end.
Qed.

End CoqLoad_0f634fec6217.
