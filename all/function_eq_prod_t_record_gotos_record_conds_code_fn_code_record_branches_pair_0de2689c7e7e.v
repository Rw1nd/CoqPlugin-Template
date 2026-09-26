(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_gotos_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0de2689c7e7e.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_gotos_unfold :
  forall f : LTL.function,
    record_gotos f = record_conds (fn_code f, record_branches f).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_0de2689c7e7e.
