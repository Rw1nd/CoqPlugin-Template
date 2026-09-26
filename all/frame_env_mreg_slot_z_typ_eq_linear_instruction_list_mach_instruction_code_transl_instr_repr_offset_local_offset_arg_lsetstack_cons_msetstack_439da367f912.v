(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_setstack_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_439da367f912.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_setstack_cases :
  forall fe r sl ofs ty k,
    transl_instr fe (Lsetstack r sl ofs ty) k =
    match sl with
    | Local => Msetstack r (Ptrofs.repr (offset_local fe ofs)) ty :: k
    | Incoming => k
    | Outgoing => Msetstack r (Ptrofs.repr (offset_arg ofs)) ty :: k
    end.
Proof.
  intros.
  destruct sl; reflexivity.
Qed.

End CoqLoad_439da367f912.
