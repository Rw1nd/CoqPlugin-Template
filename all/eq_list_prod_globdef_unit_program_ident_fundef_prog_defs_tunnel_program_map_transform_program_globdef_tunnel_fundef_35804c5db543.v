(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_program_defs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35804c5db543.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_program_defs :
  forall p : LTL.program,
    prog_defs (tunnel_program p) =
    List.map (transform_program_globdef tunnel_fundef) (prog_defs p).
Proof.
  intros.
  unfold tunnel_program, transform_program.
  simpl.
  reflexivity.
Qed.

End CoqLoad_35804c5db543.
