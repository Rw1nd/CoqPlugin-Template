(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ba6f20e1581a.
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


(* Extracted target lemma. *)
Lemma restore_callee_save_app :
  forall fe k1 k2,
    restore_callee_save fe (k1 ++ k2) =
    restore_callee_save fe k1 ++ k2.
Proof.
  intros.
  unfold restore_callee_save.
  apply restore_callee_save_rec_app.
Qed.

End CoqLoad_ba6f20e1581a.
