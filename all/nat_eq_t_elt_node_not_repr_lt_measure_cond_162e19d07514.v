(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_cond_gt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_162e19d07514.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.

Lemma user_measure_cond_at_target:
  forall u pc s1 s2 rk x,
    Tunneling.U.repr u s1 <> pc ->
    Tunneling.U.repr u x = pc ->
    measure_cond u pc s1 s2 rk x =
    (rk x + Nat.max (rk s1) (rk s2) + 1)%nat.
Proof.
  intros u pc s1 s2 rk x Hneq Hx.
  unfold measure_cond.
  destruct (peq (Tunneling.U.repr u s1) pc); [congruence|].
  destruct (peq (Tunneling.U.repr u x) pc); [reflexivity|congruence].
Qed.


(* Extracted target lemma. *)
Lemma user_measure_cond_gt:
  forall u pc s1 s2 rk x,
    Tunneling.U.repr u s1 <> pc ->
    Tunneling.U.repr u x = pc ->
    (rk x < measure_cond u pc s1 s2 rk x)%nat.
Proof.
  intros u pc s1 s2 rk x Hneq Hx.
  rewrite user_measure_cond_at_target by auto.
  lia.
Qed.

End CoqLoad_162e19d07514.
