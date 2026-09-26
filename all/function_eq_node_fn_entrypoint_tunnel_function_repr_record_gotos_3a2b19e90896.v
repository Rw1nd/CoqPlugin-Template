(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_function_entrypoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3a2b19e90896.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_function_entrypoint :
  forall f : LTL.function,
    fn_entrypoint (tunnel_function f) =
    U.repr (record_gotos f) (fn_entrypoint f).
Proof.
  intros.
  unfold tunnel_function.
  simpl.
  reflexivity.
Qed.

End CoqLoad_3a2b19e90896.
