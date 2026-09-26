(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: instr_within_bounds_getstack_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_295a521aeb1c.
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
Lemma instr_within_bounds_getstack_user:
  forall b sl ofs ty r,
    instr_within_bounds b (Lgetstack sl ofs ty r) <->
    slot_within_bounds b sl ofs ty /\ mreg_within_bounds b r.
Proof.
  reflexivity.
Qed.

End CoqLoad_295a521aeb1c.
