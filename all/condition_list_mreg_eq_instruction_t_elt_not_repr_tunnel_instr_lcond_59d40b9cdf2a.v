(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_cond_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_59d40b9cdf2a.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_instr_cond_neq :
  forall u cond args s1 s2,
    U.repr u s1 <> U.repr u s2 ->
    tunnel_instr u (Lcond cond args s1 s2) =
    Lcond cond args (U.repr u s1) (U.repr u s2).
Proof.
  intros u cond args s1 s2 H.
  unfold tunnel_instr.
  destruct (peq (U.repr u s1) (U.repr u s2)) as [E|E].
  - contradiction.
  - reflexivity.
Qed.

End CoqLoad_59d40b9cdf2a.
