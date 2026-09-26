(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_parent_locset_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_098052abf847.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_parent_locset_nil:
  parent_locset nil = Locmap.init Vundef.
Proof.
  reflexivity.
Qed.

End CoqLoad_098052abf847.
