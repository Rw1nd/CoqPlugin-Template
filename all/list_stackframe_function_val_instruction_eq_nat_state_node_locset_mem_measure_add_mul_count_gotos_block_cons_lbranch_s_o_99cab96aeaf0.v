(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_99cab96aeaf0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_branch:
  forall s f sp pc bb ls m,
    measure (Block s f sp (Lbranch pc :: bb) ls m) =
    (count_gotos f pc * 2 + 1)%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_99cab96aeaf0.
