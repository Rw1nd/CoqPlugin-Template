(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_jumptable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d80c3b7766f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_instr_jumptable :
  forall u arg tbl,
    tunnel_instr u (Ljumptable arg tbl) =
    Ljumptable arg (List.map (U.repr u) tbl).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_9d80c3b7766f.
