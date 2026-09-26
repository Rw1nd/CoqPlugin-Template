(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_remove_equations_builtin_res_BR_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68999f10eb16.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_remove_equations_builtin_res_BR_none :
  forall env e,
    remove_equations_builtin_res env BR_none BR_none e = Some e.
Proof.
  reflexivity.
Qed.

End CoqLoad_68999f10eb16.
