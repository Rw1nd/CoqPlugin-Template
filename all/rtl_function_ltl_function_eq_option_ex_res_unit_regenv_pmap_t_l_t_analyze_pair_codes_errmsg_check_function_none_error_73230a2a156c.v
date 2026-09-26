(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_check_function_analyze_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_73230a2a156c.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_check_function_analyze_none :
  forall rtl ltl env,
    analyze rtl env (pair_codes rtl ltl) = None ->
    exists m, check_function rtl ltl env = Error m.
Proof.
  intros.
  unfold check_function.
  rewrite H.
  eexists.
  reflexivity.
Qed.

End CoqLoad_73230a2a156c.
