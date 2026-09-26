(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_program_public
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67cce11461d1.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_program_public :
  forall p : LTL.program,
    prog_public (tunnel_program p) = prog_public p.
Proof.
  intros.
  unfold tunnel_program, transform_program.
  simpl.
  reflexivity.
Qed.

End CoqLoad_67cce11461d1.
