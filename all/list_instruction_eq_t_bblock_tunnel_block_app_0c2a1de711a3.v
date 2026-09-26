(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c2a1de711a3.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_app :
  forall u b1 b2,
    tunnel_block u (List.app b1 b2) =
    List.app (tunnel_block u b1) (tunnel_block u b2).
Proof.
  intros u b1 b2.
  induction b1 as [|i b1 IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_0c2a1de711a3.
