(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_reg_stack_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b03b3d661754.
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
Lemma loc_diff_reg_stack_l :
  forall r sl ofs ty, Loc.diff (R r) (S sl ofs ty).
Proof.
  intros; simpl; exact I.
Qed.

End CoqLoad_b03b3d661754.
