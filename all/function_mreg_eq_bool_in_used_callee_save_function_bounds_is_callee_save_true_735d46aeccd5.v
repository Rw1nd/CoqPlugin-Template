(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_used_callee_save_prop_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_735d46aeccd5.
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
Lemma function_bounds_used_callee_save_prop_user:
  forall f r,
    In r (used_callee_save (function_bounds f)) ->
    is_callee_save r = true.
Proof.
  intros f r HIn.
  apply (used_callee_save_prop (function_bounds f)).
  exact HIn.
Qed.

End CoqLoad_735d46aeccd5.
