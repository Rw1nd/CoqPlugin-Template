(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_eagree_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_02e153a9ebda.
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

Lemma need_iagree_refl:
  forall (p : int) (mask : int),
    NeedDomain.iagree p p mask.
Proof.
  intros p mask i Hi Hbit.
  reflexivity.
Qed.

Lemma need_lagree_refl:
  forall (p : int64) (mask : int64),
    NeedDomain.lagree p p mask.
Proof.
  intros p mask i Hi Hbit.
  reflexivity.
Qed.

Lemma need_vagree_refl:
  forall (v : val) (x : NeedDomain.nval),
    NeedDomain.vagree v v x.
Proof.
  intros v x.
  destruct x; destruct v; simpl; auto using need_iagree_refl, need_lagree_refl, Val.lessdef_refl.
Qed.


(* Extracted target lemma. *)
Lemma need_eagree_refl:
  forall (e : regset) (ne : NeedDomain.nenv),
    NeedDomain.eagree e e ne.
Proof.
  unfold NeedDomain.eagree.
  intros e ne r.
  apply need_vagree_refl.
Qed.

End CoqLoad_02e153a9ebda.
