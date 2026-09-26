(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_882afbbc6433.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_cons :
  forall u i tl,
    tunnel_block u (i :: tl) = tunnel_instr u i :: tunnel_block u tl.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_882afbbc6433.
