(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_branch_shape
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_08e7cfe53cb4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_branch_shape:
  forall s f sp pc bb ls m,
    exists k, measure (Block s f sp (Lbranch pc :: bb) ls m) = (2 * k + 1)%nat.
Proof.
  intros.
  exists (count_gotos f pc).
  simpl.
  lia.
Qed.

End CoqLoad_08e7cfe53cb4.
