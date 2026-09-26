(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_branch_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_41d64e5102df.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_branch_id:
  forall u pc s rk x,
    Tunneling.U.repr u s = pc ->
    measure_branch u pc s rk x = rk x.
Proof.
  intros u pc s rk x Hrepr.
  unfold measure_branch.
  destruct (peq (Tunneling.U.repr u s) pc); auto.
  congruence.
Qed.

End CoqLoad_41d64e5102df.
