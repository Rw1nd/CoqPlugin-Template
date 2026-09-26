(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_fundef_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab8be80afb63.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_fundef_unfold :
  forall f : LTL.fundef,
    tunnel_fundef f = transf_fundef tunnel_function f.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_ab8be80afb63.
