(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_branch_head_only
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c25b54b96b8.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_branch_head_only :
  forall uf pc s tl1 tl2,
    record_branch uf pc (Lbranch s :: tl1) =
    record_branch uf pc (Lbranch s :: tl2).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_6c25b54b96b8.
