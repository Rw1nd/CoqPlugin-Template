(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_program_main
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49c186a246e9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_program_main :
  forall p : LTL.program,
    prog_main (tunnel_program p) = prog_main p.
Proof.
  intros.
  unfold tunnel_program, transform_program.
  simpl.
  reflexivity.
Qed.

End CoqLoad_49c186a246e9.
