(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: measure_state_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce2f8be1fe28.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma measure_state_unfold :
  forall c u,
    measure_state (c, u) = PTree_Properties.cardinal c.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_ce2f8be1fe28.
