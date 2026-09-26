(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_branch_ge
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_590c23ceb1f1.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_branch_ge:
  forall u pc s rk x,
    (rk x <= measure_branch u pc s rk x)%nat.
Proof.
  intros u pc s rk x.
  unfold measure_branch.
  destruct (peq (Tunneling.U.repr u s) pc).
  - lia.
  - destruct (peq (Tunneling.U.repr u x) pc); lia.
Qed.

End CoqLoad_590c23ceb1f1.
