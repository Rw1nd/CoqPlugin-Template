(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aef72363fc62.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_length :
  forall u b,
    List.length (tunnel_block u b) = List.length b.
Proof.
  intros u b.
  induction b as [|i tl IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_aef72363fc62.
