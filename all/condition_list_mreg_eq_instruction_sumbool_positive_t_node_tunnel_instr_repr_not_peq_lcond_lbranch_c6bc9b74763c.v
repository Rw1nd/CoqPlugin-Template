(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_cond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c6bc9b74763c.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_instr_cond :
  forall u cond args s1 s2,
    tunnel_instr u (Lcond cond args s1 s2) =
    if peq (U.repr u s1) (U.repr u s2)
    then Lbranch (U.repr u s1)
    else Lcond cond args (U.repr u s1) (U.repr u s2).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_c6bc9b74763c.
