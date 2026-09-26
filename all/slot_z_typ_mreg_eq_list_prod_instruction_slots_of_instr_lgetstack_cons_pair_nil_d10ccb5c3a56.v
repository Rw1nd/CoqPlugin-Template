(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: slots_of_instr_getstack_eq_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d10ccb5c3a56.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.


(* Extracted target lemma. *)
Lemma slots_of_instr_getstack_eq_user:
  forall sl ofs ty r,
    slots_of_instr (Lgetstack sl ofs ty r) = (sl, ofs, ty) :: nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_d10ccb5c3a56.
