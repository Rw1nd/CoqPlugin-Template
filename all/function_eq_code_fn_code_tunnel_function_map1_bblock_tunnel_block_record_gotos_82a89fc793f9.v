(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_function_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_82a89fc793f9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_function_code :
  forall f : LTL.function,
    fn_code (tunnel_function f) =
    PTree.map1 (tunnel_block (record_gotos f)) (fn_code f).
Proof.
  intros.
  unfold tunnel_function.
  simpl.
  reflexivity.
Qed.

End CoqLoad_82a89fc793f9.
