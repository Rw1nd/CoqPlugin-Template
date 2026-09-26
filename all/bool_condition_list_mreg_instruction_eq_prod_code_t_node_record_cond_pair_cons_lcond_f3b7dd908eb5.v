(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_cond_head_only
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3b7dd908eb5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma record_cond_head_only :
  forall c u flag pc cond args s1 s2 tl1 tl2,
    record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl1) =
    record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl2).
Proof.
  intros.
  unfold record_cond.
  simpl.
  reflexivity.
Qed.

End CoqLoad_f3b7dd908eb5.
