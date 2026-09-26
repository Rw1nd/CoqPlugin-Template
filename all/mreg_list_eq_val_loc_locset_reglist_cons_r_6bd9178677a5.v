(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_reglist_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6bd9178677a5.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_reglist_cons:
  forall rs r rl,
    reglist rs (r :: rl) = rs (R r) :: reglist rs rl.
Proof.
  reflexivity.
Qed.

End CoqLoad_6bd9178677a5.
