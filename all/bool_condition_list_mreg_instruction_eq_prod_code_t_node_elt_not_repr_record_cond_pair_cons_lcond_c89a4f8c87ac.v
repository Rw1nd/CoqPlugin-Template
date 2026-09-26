(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_cond_preserves_flag_on_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c89a4f8c87ac.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.

Lemma record_cond_neq :
  forall c u flag pc cond args s1 s2 tl,
    U.repr u s1 <> U.repr u s2 ->
    record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl) =
    (c, u, flag).
Proof.
  intros c u flag pc cond args s1 s2 tl H.
  unfold record_cond.
  simpl.
  destruct (peq (U.repr u s1) (U.repr u s2)) as [E|E].
  - contradiction.
  - reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma record_cond_preserves_flag_on_neq :
  forall c u flag pc cond args s1 s2 tl,
    U.repr u s1 <> U.repr u s2 ->
    match record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl) with
    | (_, _, changed) => changed
    end = flag.
Proof.
  intros.
  rewrite record_cond_neq by exact H.
  simpl.
  reflexivity.
Qed.

End CoqLoad_c89a4f8c87ac.
