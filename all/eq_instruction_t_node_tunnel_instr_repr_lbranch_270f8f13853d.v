(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_270f8f13853d.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_instr_branch :
  forall u s,
    tunnel_instr u (Lbranch s) = Lbranch (U.repr u s).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_270f8f13853d.
