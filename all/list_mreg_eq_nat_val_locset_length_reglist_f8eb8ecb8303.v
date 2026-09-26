(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_reglist_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8eb8ecb8303.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_reglist_length:
  forall rs rl,
    length (reglist rs rl) = length rl.
Proof.
  intros rs rl.
  unfold reglist.
  rewrite map_length.
  reflexivity.
Qed.

End CoqLoad_f8eb8ecb8303.
