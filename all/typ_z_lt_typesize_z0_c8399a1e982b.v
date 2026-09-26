(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_typesize_pos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c8399a1e982b.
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
Lemma loc_typesize_pos :
  forall ty, 0 < typesize ty.
Proof.
  intros ty; destruct ty; simpl; lia.
Qed.

End CoqLoad_c8399a1e982b.
