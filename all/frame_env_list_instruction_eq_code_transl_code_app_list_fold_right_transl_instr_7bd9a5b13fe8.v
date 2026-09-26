(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_code_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7bd9a5b13fe8.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma transl_code_app_cont :
  forall fe c1 c2 k,
    list_fold_right (transl_instr fe) (c1 ++ c2) k =
    list_fold_right (transl_instr fe) c1
      (list_fold_right (transl_instr fe) c2 k).
Proof.
  intros fe c1 c2 k.
  rewrite (list_fold_right_spec (transl_instr fe) (c1 ++ c2) k).
  rewrite
    (list_fold_right_spec (transl_instr fe) c1
       (list_fold_right (transl_instr fe) c2 k)).
  rewrite (list_fold_right_spec (transl_instr fe) c2 k).
  rewrite (fold_right_app (transl_instr fe) c1 c2 k).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma transl_code_app :
  forall fe c1 c2,
    transl_code fe (c1 ++ c2) =
    list_fold_right (transl_instr fe) c1 (transl_code fe c2).
Proof.
  intros.
  unfold transl_code.
  apply transl_code_app_cont.
Qed.

End CoqLoad_7bd9a5b13fe8.
