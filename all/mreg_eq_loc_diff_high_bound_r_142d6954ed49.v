(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_high_bound_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_142d6954ed49.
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
Lemma loc_diff_high_bound_reg :
  forall r, OrderedLoc.diff_high_bound (R r) = R r.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_142d6954ed49.
