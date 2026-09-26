(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_bound_outgoing_eq_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e989c1fa6e1b.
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
Lemma function_bounds_bound_outgoing_eq_user:
  forall f,
    bound_outgoing (function_bounds f) =
    Z.max (max_over_instrs f outgoing_space)
          (max_over_slots_of_funct f outgoing_slot).
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

End CoqLoad_e989c1fa6e1b.
