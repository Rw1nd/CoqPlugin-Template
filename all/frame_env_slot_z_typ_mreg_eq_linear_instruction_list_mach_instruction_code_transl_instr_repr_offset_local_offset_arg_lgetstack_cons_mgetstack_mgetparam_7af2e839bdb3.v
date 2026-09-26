(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_getstack_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7af2e839bdb3.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_getstack_cases :
  forall fe sl ofs ty r k,
    transl_instr fe (Lgetstack sl ofs ty r) k =
    match sl with
    | Local => Mgetstack (Ptrofs.repr (offset_local fe ofs)) ty r :: k
    | Incoming => Mgetparam (Ptrofs.repr (offset_arg ofs)) ty r :: k
    | Outgoing => Mgetstack (Ptrofs.repr (offset_arg ofs)) ty r :: k
    end.
Proof.
  intros.
  destruct sl; reflexivity.
Qed.

End CoqLoad_7af2e839bdb3.
