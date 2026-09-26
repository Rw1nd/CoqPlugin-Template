(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_cond_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a266dd465aa7.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_cond_nil :
  forall st pc,
    record_cond st pc nil = st.
Proof.
  intros.
  destruct st as [[c u] flag].
  reflexivity.
Qed.

End CoqLoad_a266dd465aa7.
