(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_program_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a5d5eb120a1.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_program_unfold :
  forall p : LTL.program,
    tunnel_program p = transform_program tunnel_fundef p.
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_3a5d5eb120a1.
