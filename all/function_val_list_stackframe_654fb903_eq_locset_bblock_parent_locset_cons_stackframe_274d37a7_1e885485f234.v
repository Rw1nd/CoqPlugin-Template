(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_parent_locset_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e885485f234.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_parent_locset_cons:
  forall f sp ls bb s,
    parent_locset (Stackframe f sp ls bb :: s) = ls.
Proof.
  reflexivity.
Qed.

End CoqLoad_1e885485f234.
