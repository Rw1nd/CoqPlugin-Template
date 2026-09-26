(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Ltailcall_prefix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_abd59ad331ab.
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
Lemma transl_instr_Ltailcall_prefix :
  forall fe sg ros k,
    transl_instr fe (Ltailcall sg ros) k =
    restore_callee_save fe [Mtailcall sg ros] ++ k.
Proof.
  intros.
  change (restore_callee_save fe ([Mtailcall sg ros] ++ k) =
          restore_callee_save fe [Mtailcall sg ros] ++ k).
  apply restore_callee_save_app.
Qed.

End CoqLoad_abd59ad331ab.
