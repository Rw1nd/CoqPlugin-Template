(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_conds_1_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_50bb14190c5e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_conds_1_unfold :
  forall c u,
    record_conds_1 (c, u) = PTree.fold record_cond c (c, u, false).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_50bb14190c5e.
