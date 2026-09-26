(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_map_correct_2_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1a53e0ee0e9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_map_correct_2_nil:
  forall fn c u rk pc,
    branch_map_correct_2 fn c u rk ->
    (fn_code fn) ! pc = Some nil ->
    Tunneling.U.repr u pc = pc.
Proof.
  intros fn c u rk pc Hcorr Hget.
  unfold branch_map_correct_2 in Hcorr.
  specialize (Hcorr pc).
  rewrite Hget in Hcorr.
  exact Hcorr.
Qed.

End CoqLoad_e1a53e0ee0e9.
