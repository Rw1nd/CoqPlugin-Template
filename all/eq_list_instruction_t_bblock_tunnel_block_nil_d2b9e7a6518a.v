(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d2b9e7a6518a.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_nil :
  forall u,
    tunnel_block u nil = nil.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_d2b9e7a6518a.
