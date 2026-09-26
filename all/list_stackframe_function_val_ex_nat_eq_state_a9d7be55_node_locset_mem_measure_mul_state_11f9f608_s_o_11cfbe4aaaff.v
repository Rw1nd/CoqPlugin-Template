(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_state_shape
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_11cfbe4aaaff.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_state_shape:
  forall s f sp pc ls m,
    exists k, measure (State s f sp pc ls m) = (2 * k)%nat.
Proof.
  intros.
  exists (count_gotos f pc).
  simpl.
  lia.
Qed.

End CoqLoad_11cfbe4aaaff.
