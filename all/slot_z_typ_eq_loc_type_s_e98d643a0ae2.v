(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_type_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e98d643a0ae2.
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
Lemma loc_type_stack :
  forall sl ofs ty, Loc.type (S sl ofs ty) = ty.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_e98d643a0ae2.
