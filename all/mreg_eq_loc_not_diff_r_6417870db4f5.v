(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: loc_diff_regs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6417870db4f5.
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
Lemma loc_diff_regs :
  forall r1 r2, r1 <> r2 -> Loc.diff (R r1) (R r2).
Proof.
  intros; simpl; exact H.
Qed.

End CoqLoad_6417870db4f5.
