(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_map_correct_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_41aca88b973f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_map_correct_nil:
  forall fn u rk pc,
    branch_map_correct fn u rk ->
    (fn_code fn) ! pc = Some nil ->
    Tunneling.U.repr u pc = pc.
Proof.
  intros fn u rk pc Hcorr Hget.
  unfold branch_map_correct in Hcorr.
  specialize (Hcorr pc).
  rewrite Hget in Hcorr.
  exact Hcorr.
Qed.

End CoqLoad_41aca88b973f.
