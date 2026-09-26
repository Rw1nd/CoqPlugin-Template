(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_cond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f3ac4ba524f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_cond:
  forall s f sp cond args pc1 pc2 bb ls m,
    measure (Block s f sp (Lcond cond args pc1 pc2 :: bb) ls m) =
    (Nat.max (count_gotos f pc1) (count_gotos f pc2) * 2 + 1)%nat.
Proof.
  reflexivity.
Qed.

End CoqLoad_3f3ac4ba524f.
