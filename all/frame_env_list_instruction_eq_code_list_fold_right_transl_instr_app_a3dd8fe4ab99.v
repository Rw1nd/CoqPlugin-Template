(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_code_app_cont
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a3dd8fe4ab99.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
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

End CoqLoad_a3dd8fe4ab99.
