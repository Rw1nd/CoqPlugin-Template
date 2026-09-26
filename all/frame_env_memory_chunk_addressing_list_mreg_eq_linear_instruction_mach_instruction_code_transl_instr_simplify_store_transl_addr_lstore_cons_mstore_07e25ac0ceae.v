(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lstore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07e25ac0ceae.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lstore :
  forall fe chunk addr args src k,
    transl_instr fe (Lstore chunk addr args src) k =
    Mstore (simplify_store chunk) (transl_addr fe addr) args src :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_07e25ac0ceae.
