(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_measure_cond_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4344a4293761.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_measure_cond_id:
  forall u pc s1 s2 rk x,
    Tunneling.U.repr u s1 = pc ->
    measure_cond u pc s1 s2 rk x = rk x.
Proof.
  intros u pc s1 s2 rk x Hrepr.
  unfold measure_cond.
  destruct (peq (Tunneling.U.repr u s1) pc); auto.
  congruence.
Qed.

End CoqLoad_4344a4293761.
