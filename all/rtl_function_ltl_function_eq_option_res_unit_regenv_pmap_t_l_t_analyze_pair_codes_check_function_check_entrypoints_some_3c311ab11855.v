(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_check_function_analyze_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c311ab11855.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_check_function_analyze_some :
  forall rtl ltl env a,
    analyze rtl env (pair_codes rtl ltl) = Some a ->
    check_function rtl ltl env =
    check_entrypoints rtl ltl env (pair_codes rtl ltl) a.
Proof.
  intros.
  unfold check_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_3c311ab11855.
