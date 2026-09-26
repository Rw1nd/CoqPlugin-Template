(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_branch_at_target
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5718b8646a61.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_branch_at_target:
  forall u pc s rk x,
    Tunneling.U.repr u s <> pc ->
    Tunneling.U.repr u x = pc ->
    measure_branch u pc s rk x = (rk x + rk s + 1)%nat.
Proof.
  intros u pc s rk x Hneq Hx.
  unfold measure_branch.
  destruct (peq (Tunneling.U.repr u s) pc); [congruence|].
  destruct (peq (Tunneling.U.repr u x) pc); [reflexivity|congruence].
Qed.

End CoqLoad_5718b8646a61.
