(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_code_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bdf49418d729.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_code_eq :
  forall fe il,
    transl_code fe il = list_fold_right (transl_instr fe) il nil.
Proof.
  intros fe il.
  induction il as [|i il IH]; simpl.
  - reflexivity.
  - try rewrite IH. reflexivity.
Qed.

End CoqLoad_bdf49418d729.
