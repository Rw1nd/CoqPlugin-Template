(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_init
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4cda702caa29.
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
Lemma locmap_get_init :
  forall l x, Locmap.get l (Locmap.init x) = x.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_4cda702caa29.
