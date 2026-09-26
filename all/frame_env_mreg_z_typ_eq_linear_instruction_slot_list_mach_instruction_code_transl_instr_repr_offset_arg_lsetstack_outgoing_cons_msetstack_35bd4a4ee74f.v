(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_setstack_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35bd4a4ee74f.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_setstack_outgoing :
  forall fe r ofs ty k,
    transl_instr fe (Lsetstack r Outgoing ofs ty) k =
    Msetstack r (Ptrofs.repr (offset_arg ofs)) ty :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_35bd4a4ee74f.
