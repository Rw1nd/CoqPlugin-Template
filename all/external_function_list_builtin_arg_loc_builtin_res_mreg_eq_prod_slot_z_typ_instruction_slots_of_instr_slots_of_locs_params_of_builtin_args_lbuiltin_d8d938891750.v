(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: slots_of_instr_builtin_eq_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d8d938891750.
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
Lemma slots_of_instr_builtin_eq_user:
  forall ef args res,
    slots_of_instr (Lbuiltin ef args res) =
    slots_of_locs (params_of_builtin_args args).
Proof.
  reflexivity.
Qed.

End CoqLoad_d8d938891750.
