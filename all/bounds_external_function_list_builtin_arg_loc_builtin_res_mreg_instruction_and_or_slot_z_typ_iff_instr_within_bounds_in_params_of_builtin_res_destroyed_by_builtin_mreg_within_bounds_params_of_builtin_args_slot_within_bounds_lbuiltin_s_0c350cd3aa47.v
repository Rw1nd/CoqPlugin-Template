(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: instr_within_bounds_lbuiltin_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c350cd3aa47.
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
Lemma instr_within_bounds_lbuiltin_user:
  forall b ef args res,
    instr_within_bounds b (Lbuiltin ef args res) <->
    (forall r,
       In r (params_of_builtin_res res) \/ In r (destroyed_by_builtin ef) ->
       mreg_within_bounds b r) /\
    (forall sl ofs ty,
       In (S sl ofs ty) (params_of_builtin_args args) ->
       slot_within_bounds b sl ofs ty).
Proof.
  reflexivity.
Qed.

End CoqLoad_0c350cd3aa47.
