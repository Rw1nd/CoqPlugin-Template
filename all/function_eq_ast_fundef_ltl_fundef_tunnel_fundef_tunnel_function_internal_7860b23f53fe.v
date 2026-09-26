(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_fundef_internal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7860b23f53fe.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_fundef_internal :
  forall f : LTL.function,
    tunnel_fundef (Internal f) = Internal (tunnel_function f).
Proof.
  intros.
  unfold tunnel_fundef, transf_fundef.
  reflexivity.
Qed.

End CoqLoad_7860b23f53fe.
