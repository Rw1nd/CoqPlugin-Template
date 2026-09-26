(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_type_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5921eb8f8d07.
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
Lemma loc_type_reg :
  forall r, Loc.type (R r) = mreg_type r.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_5921eb8f8d07.
