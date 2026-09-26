(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_funsig_internal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ddc173ab4395.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_funsig_internal:
  forall f,
    funsig (Internal f) = fn_sig f.
Proof.
  reflexivity.
Qed.

End CoqLoad_ddc173ab4395.
