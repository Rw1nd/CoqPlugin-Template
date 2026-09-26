(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: measure_state_same_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_27d334658807.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma measure_state_same_code :
  forall c u1 u2,
    measure_state (c, u1) = measure_state (c, u2).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_27d334658807.
