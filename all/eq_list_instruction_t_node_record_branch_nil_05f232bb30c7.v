(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_branch_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_05f232bb30c7.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_branch_nil :
  forall uf pc,
    record_branch uf pc nil = uf.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_05f232bb30c7.
