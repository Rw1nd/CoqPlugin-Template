(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_branches_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3626c069189e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_branches_unfold :
  forall f : LTL.function,
    record_branches f = PTree.fold record_branch (fn_code f) U.empty.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_3626c069189e.
