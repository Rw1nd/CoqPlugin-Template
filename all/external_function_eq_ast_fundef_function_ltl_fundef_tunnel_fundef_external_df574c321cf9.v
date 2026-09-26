(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_fundef_external
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_df574c321cf9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_fundef_external :
  forall ef : external_function,
    tunnel_fundef (External ef) = External ef.
Proof.
  intros.
  unfold tunnel_fundef, transf_fundef.
  reflexivity.
Qed.

End CoqLoad_df574c321cf9.
