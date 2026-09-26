(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_within_bounds_inv_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ea360ada3a7d.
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
Lemma function_within_bounds_inv_user:
  forall f b instr,
    function_within_bounds f b ->
    In instr f.(fn_code) ->
    instr_within_bounds b instr.
Proof.
  intros f b instr H HIn.
  unfold function_within_bounds in H.
  apply H.
  exact HIn.
Qed.

End CoqLoad_ea360ada3a7d.
