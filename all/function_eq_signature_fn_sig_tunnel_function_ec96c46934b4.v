(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_function_sig
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ec96c46934b4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_function_sig :
  forall f : LTL.function,
    fn_sig (tunnel_function f) = fn_sig f.
Proof.
  intros.
  unfold tunnel_function.
  simpl.
  reflexivity.
Qed.

End CoqLoad_ec96c46934b4.
