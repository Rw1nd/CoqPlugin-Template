(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_stack_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_981fa9059b89.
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
Lemma loc_diff_stack_right :
  forall sl d1 t1 d2 t2,
    d2 + typesize t2 <= d1 ->
    Loc.diff (S sl d1 t1) (S sl d2 t2).
Proof.
  intros; simpl; right; right; exact H.
Qed.

End CoqLoad_981fa9059b89.
