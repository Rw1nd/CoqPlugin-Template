(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_state
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9c423c03772.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_state:
  forall s f sp pc ls m,
    measure (State s f sp pc ls m) = (count_gotos f pc * 2)%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_c9c423c03772.
