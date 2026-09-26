(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_branch_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a4e8a21b7718.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_branch_other:
  forall u pc s rk x,
    Tunneling.U.repr u s <> pc ->
    Tunneling.U.repr u x <> pc ->
    measure_branch u pc s rk x = rk x.
Proof.
  intros u pc s rk x Hneqs Hneqx.
  unfold measure_branch.
  destruct (peq (Tunneling.U.repr u s) pc); [congruence|].
  destruct (peq (Tunneling.U.repr u x) pc); [congruence|].
  reflexivity.
Qed.

End CoqLoad_a4e8a21b7718.
