(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_addr_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_041f0ad84750.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_addr_cases :
  forall fe addr,
    transl_addr fe addr =
    match addr with
    | Ainstack ofs =>
        Ainstack (Ptrofs.add ofs (Ptrofs.repr (fe_stack_data fe)))
    | _ => addr
    end.
Proof.
  intros.
  destruct addr; reflexivity.
Qed.

End CoqLoad_041f0ad84750.
