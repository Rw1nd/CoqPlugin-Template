(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_undef_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b134d06a22c.
From Coq Require Import OrderedType.

From compcert Require Import Coqlib Maps Ordered AST Values.

From compcert Require Export Machregs.

From compcert Require Import Locations.

Require Import List ZArith Lia.

Definition getpair := Locmap.getpair.

Definition setpair := Locmap.setpair.

Definition setres := Locmap.setres.

Import ListNotations.

Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma locmap_undef_nil :
  forall m, Locmap.undef nil m = m.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_3b134d06a22c.
