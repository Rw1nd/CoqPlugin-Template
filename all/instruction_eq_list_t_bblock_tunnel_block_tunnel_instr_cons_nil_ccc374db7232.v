(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ccc374db7232.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_singleton :
  forall u i,
    tunnel_block u (i :: nil) = tunnel_instr u i :: nil.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_ccc374db7232.
