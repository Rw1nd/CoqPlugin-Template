(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_function_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c812319d2942.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_function_unfold :
  forall f : LTL.function,
    tunnel_function f =
    let u := record_gotos f in
    mkfunction (fn_sig f) (fn_stacksize f)
      (PTree.map1 (tunnel_block u) (fn_code f))
      (U.repr u (fn_entrypoint f)).
Proof.
  intros.
  reflexivity.
Qed.

End CoqLoad_c812319d2942.
