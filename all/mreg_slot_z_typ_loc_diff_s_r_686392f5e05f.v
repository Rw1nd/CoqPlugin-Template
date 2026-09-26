(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_reg_stack_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_686392f5e05f.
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

Lemma loc_diff_sym :
  forall l1 l2, Loc.diff l1 l2 -> Loc.diff l2 l1.
Proof.
  intros l1 l2 H.
  eapply Loc.diff_sym; eassumption.
Qed.

Lemma loc_diff_reg_stack_l :
  forall r sl ofs ty, Loc.diff (R r) (S sl ofs ty).
Proof.
  intros; simpl; exact I.
Qed.


(* Extracted target lemma. *)
Lemma loc_diff_reg_stack_r :
  forall r sl ofs ty, Loc.diff (S sl ofs ty) (R r).
Proof.
  intros; apply loc_diff_sym; apply loc_diff_reg_stack_l.
Qed.

End CoqLoad_686392f5e05f.
