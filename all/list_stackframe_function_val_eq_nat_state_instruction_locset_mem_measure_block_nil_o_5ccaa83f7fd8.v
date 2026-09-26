(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5ccaa83f7fd8.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_nil:
  forall s f sp ls m,
    measure (Block s f sp nil ls m) = 0%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_5ccaa83f7fd8.
