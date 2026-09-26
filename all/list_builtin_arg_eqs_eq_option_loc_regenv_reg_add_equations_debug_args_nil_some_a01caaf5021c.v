(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_add_equations_debug_args_nil_rhs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a01caaf5021c.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_add_equations_debug_args_nil_rhs :
  forall env args e,
    add_equations_debug_args env args nil e = Some e.
Proof.
  intros.
  destruct args; reflexivity.
Qed.

End CoqLoad_a01caaf5021c.
