(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_block_cond_shape
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1685b78cd92e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_block_cond_shape:
  forall s f sp cond args pc1 pc2 bb ls m,
    exists k,
      measure (Block s f sp (Lcond cond args pc1 pc2 :: bb) ls m) = (2 * k + 1)%nat.
Proof.
  intros.
  exists (Nat.max (count_gotos f pc1) (count_gotos f pc2)).
  simpl.
  lia.
Qed.

End CoqLoad_1685b78cd92e.
