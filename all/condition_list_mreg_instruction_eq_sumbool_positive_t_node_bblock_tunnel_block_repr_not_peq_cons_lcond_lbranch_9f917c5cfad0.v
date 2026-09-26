(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_head_cond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f917c5cfad0.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_head_cond :
  forall u cond args s1 s2 tl,
    tunnel_block u (Lcond cond args s1 s2 :: tl) =
    (if peq (U.repr u s1) (U.repr u s2)
     then Lbranch (U.repr u s1)
     else Lcond cond args (U.repr u s1) (U.repr u s2))
    :: tunnel_block u tl.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_9f917c5cfad0.
