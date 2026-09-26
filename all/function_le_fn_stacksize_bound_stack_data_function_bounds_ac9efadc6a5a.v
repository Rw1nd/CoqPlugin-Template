(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_bound_stack_data_ge_stacksize_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac9efadc6a5a.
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

Lemma function_bounds_bound_stack_data_eq_user:
  forall f,
    bound_stack_data (function_bounds f) =
    Z.max f.(fn_stacksize) 0.
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma function_bounds_bound_stack_data_ge_stacksize_user:
  forall f,
    f.(fn_stacksize) <= bound_stack_data (function_bounds f).
Proof.
  intros f.
  rewrite function_bounds_bound_stack_data_eq_user.
  apply Z.le_max_l.
Qed.

End CoqLoad_ac9efadc6a5a.
