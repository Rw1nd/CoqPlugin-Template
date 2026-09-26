(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_reglist_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3e20e8399fe.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_reglist_app:
  forall rs rl1 rl2,
    reglist rs (rl1 ++ rl2) = reglist rs rl1 ++ reglist rs rl2.
Proof.
  intros rs rl1 rl2.
  unfold reglist.
  rewrite map_app.
  reflexivity.
Qed.

End CoqLoad_d3e20e8399fe.
