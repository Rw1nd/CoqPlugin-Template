(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_cond_positive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c5dc956d332f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_cond_positive:
  forall s f sp cond args pc1 pc2 bb ls m,
    (0 < measure (Block s f sp (Lcond cond args pc1 pc2 :: bb) ls m))%nat.
Proof.
  intros.
  simpl.
  lia.
Qed.

End CoqLoad_c5dc956d332f.
