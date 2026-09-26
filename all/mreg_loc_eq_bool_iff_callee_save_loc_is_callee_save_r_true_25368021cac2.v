(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_callee_save_loc_R_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_25368021cac2.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_callee_save_loc_R_iff :
  forall r, callee_save_loc (R r) <-> is_callee_save r = true.
Proof.
  intros r; simpl; split; auto.
Qed.

End CoqLoad_25368021cac2.
