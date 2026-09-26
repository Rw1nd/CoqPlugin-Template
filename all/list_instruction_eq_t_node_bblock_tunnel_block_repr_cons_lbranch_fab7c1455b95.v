(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_head_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fab7c1455b95.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_head_branch :
  forall u s tl,
    tunnel_block u (Lbranch s :: tl) =
    Lbranch (U.repr u s) :: tunnel_block u tl.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_fab7c1455b95.
