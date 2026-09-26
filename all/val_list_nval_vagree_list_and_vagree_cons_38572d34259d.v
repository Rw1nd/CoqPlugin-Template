(* Source: extracted_lemmas-gpt/compcert/compcert_46_backend_NeedDomain.v
   Target lemma: need_vagree_list_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_38572d34259d.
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
Lemma need_vagree_list_cons_inv:
  forall (v1 v2 : val) (vl1 vl2 : list val)
         (nv1 : NeedDomain.nval) (nvl : list NeedDomain.nval),
    NeedDomain.vagree_list (v1 :: vl1) (v2 :: vl2) (nv1 :: nvl) ->
    NeedDomain.vagree v1 v2 nv1 /\
    NeedDomain.vagree_list vl1 vl2 nvl.
Proof.
  intros v1 v2 vl1 vl2 nv1 nvl H.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_38572d34259d.
