(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_high_bound_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0bf3a098acb.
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
Lemma loc_diff_high_bound_stack :
  forall sl ofs ty,
    OrderedLoc.diff_high_bound (S sl ofs ty) =
    S sl (ofs + typesize ty - 1) Tlong.
Proof.
  intros; reflexivity.
Qed.

End CoqLoad_c0bf3a098acb.
