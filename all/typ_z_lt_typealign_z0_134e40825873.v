(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_typealign_pos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_134e40825873.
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
Lemma loc_typealign_pos :
  forall ty, 0 < typealign ty.
Proof.
  intros ty; destruct ty; simpl; lia.
Qed.

End CoqLoad_134e40825873.
