(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c4d95a02c31.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_unfold :
  forall u b,
    tunnel_block u b = List.map (tunnel_instr u) b.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_2c4d95a02c31.
