(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: save_callee_save_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c116adbb40d.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma save_callee_save_eq :
  forall fe k,
    save_callee_save fe k =
    save_callee_save_rec (fe_used_callee_save fe) (fe_ofs_callee_save fe) k.
Proof.
  reflexivity.
Qed.

End CoqLoad_6c116adbb40d.
