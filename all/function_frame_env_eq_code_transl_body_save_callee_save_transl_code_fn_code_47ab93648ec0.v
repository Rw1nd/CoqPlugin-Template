(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_body_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47ab93648ec0.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_body_eq :
  forall f fe,
    transl_body f fe = save_callee_save fe (transl_code fe (Linear.fn_code f)).
Proof.
  reflexivity.
Qed.

End CoqLoad_47ab93648ec0.
