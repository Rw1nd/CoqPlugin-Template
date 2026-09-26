(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_add_equations_builtin_arg_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a48b0af10590.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_add_equations_builtin_arg_reg :
  forall env r l e,
    add_equations_builtin_arg env (BA r) (BA l) e =
    Some (add_equation (Eq Full r l) e).
Proof.
  reflexivity.
Qed.

End CoqLoad_a48b0af10590.
