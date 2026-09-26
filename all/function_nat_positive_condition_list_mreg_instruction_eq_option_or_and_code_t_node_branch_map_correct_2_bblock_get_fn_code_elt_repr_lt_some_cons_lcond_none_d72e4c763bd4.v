(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_branch_map_correct_2_cond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d72e4c763bd4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_branch_map_correct_2_cond:
  forall fn c u rk pc cond args s1 s2 b,
    branch_map_correct_2 fn c u rk ->
    (fn_code fn) ! pc = Some (Lcond cond args s1 s2 :: b) ->
    Tunneling.U.repr u pc = pc \/
    (c ! pc = None /\
     Tunneling.U.repr u pc = Tunneling.U.repr u s1 /\
     Tunneling.U.repr u pc = Tunneling.U.repr u s2 /\
     (rk s1 < rk pc)%nat /\
     (rk s2 < rk pc)%nat).
Proof.
  intros fn c u rk pc cond args s1 s2 b Hcorr Hget.
  unfold branch_map_correct_2 in Hcorr.
  specialize (Hcorr pc).
  rewrite Hget in Hcorr.
  exact Hcorr.
Qed.

End CoqLoad_d72e4c763bd4.
