(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_head_jumptable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d40cce581f7e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_head_jumptable :
  forall u arg tbl tl,
    tunnel_block u (Ljumptable arg tbl :: tl) =
    Ljumptable arg (List.map (U.repr u) tbl) :: tunnel_block u tl.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_d40cce581f7e.
