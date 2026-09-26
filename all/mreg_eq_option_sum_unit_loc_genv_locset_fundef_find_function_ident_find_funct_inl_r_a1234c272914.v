(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_find_function_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1234c272914.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_find_function_inl:
  forall ge r rs,
    find_function ge (inl r) rs = Genv.find_funct ge (rs (R r)).
Proof.
  reflexivity.
Qed.

End CoqLoad_a1234c272914.
