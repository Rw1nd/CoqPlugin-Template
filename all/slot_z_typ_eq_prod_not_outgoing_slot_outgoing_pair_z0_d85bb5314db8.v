(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: outgoing_slot_nonoutgoing_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d85bb5314db8.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.


(* Extracted target lemma. *)
Lemma outgoing_slot_nonoutgoing_user:
  forall sl ofs ty,
    sl <> Outgoing ->
    outgoing_slot (sl, ofs, ty) = 0.
Proof.
  intros sl ofs ty H.
  destruct sl; simpl; auto.
  contradiction.
Qed.

End CoqLoad_d85bb5314db8.
