(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_function_stacksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61acdae8c6b9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_function_stacksize :
  forall f : LTL.function,
    fn_stacksize (tunnel_function f) = fn_stacksize f.
Proof.
  intros.
  unfold tunnel_function.
  simpl.
  reflexivity.
Qed.

End CoqLoad_61acdae8c6b9.
