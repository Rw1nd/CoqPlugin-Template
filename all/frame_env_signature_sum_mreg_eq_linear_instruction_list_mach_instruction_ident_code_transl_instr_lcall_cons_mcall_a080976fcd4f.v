(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a080976fcd4f.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lcall :
  forall fe sg ros k,
    transl_instr fe (Lcall sg ros) k =
    Mcall sg ros :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_a080976fcd4f.
