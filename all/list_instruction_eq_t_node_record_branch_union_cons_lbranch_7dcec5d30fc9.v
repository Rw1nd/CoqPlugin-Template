(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_branch_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7dcec5d30fc9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_branch_branch :
  forall uf pc s tl,
    record_branch uf pc (Lbranch s :: tl) = U.union uf pc s.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_7dcec5d30fc9.
