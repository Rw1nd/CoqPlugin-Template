(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a4e099fecb3.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lload :
  forall fe chunk addr args dst k,
    transl_instr fe (Lload chunk addr args dst) k =
    Mload (simplify_load chunk) (transl_addr fe addr) args dst :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_8a4e099fecb3.
