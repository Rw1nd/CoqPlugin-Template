(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_map_correct_1_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6085eebc0cab.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_map_correct_1_branch:
  forall c u rk pc s b,
    branch_map_correct_1 c u rk ->
    c ! pc = Some (Lbranch s :: b) ->
    Tunneling.U.repr u pc = pc \/
    (Tunneling.U.repr u pc = Tunneling.U.repr u s /\ (rk s < rk pc)%nat).
Proof.
  intros c u rk pc s b Hcorr Hget.
  unfold branch_map_correct_1 in Hcorr.
  specialize (Hcorr pc).
  rewrite Hget in Hcorr.
  exact Hcorr.
Qed.

End CoqLoad_6085eebc0cab.
