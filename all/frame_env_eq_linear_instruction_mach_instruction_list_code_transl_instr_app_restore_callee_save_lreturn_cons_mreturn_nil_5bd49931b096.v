(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lreturn_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5bd49931b096.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma restore_callee_save_rec_app :
  forall rl ofs k1 k2,
    restore_callee_save_rec rl ofs (k1 ++ k2) =
    restore_callee_save_rec rl ofs k1 ++ k2.
Proof.
  induction rl as [|r rl IH]; intros ofs k1 k2; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.

Lemma restore_callee_save_app :
  forall fe k1 k2,
    restore_callee_save fe (k1 ++ k2) =
    restore_callee_save fe k1 ++ k2.
Proof.
  intros.
  unfold restore_callee_save.
  apply restore_callee_save_rec_app.
Qed.


(* Extracted target lemma. *)
Lemma transl_instr_Lreturn_prefix :
  forall fe k,
    transl_instr fe Lreturn k =
    restore_callee_save fe [Mreturn] ++ k.
Proof.
  intros.
  change (restore_callee_save fe ([Mreturn] ++ k) =
          restore_callee_save fe [Mreturn] ++ k).
  apply restore_callee_save_app.
Qed.

End CoqLoad_5bd49931b096.
