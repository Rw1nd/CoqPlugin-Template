(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_cond_sets_flag_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_043e386ff916.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.

Lemma record_cond_eq :
  forall c u flag pc cond args s1 s2 tl,
    U.repr u s1 = U.repr u s2 ->
    record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl) =
    (PTree.remove pc c, U.union u pc s1, true).
Proof.
  intros c u flag pc cond args s1 s2 tl H.
  unfold record_cond.
  simpl.
  rewrite H.
  destruct (peq (U.repr u s2) (U.repr u s2)) as [E|E].
  - reflexivity.
  - exfalso; apply E; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma record_cond_sets_flag_true :
  forall c u flag pc cond args s1 s2 tl,
    U.repr u s1 = U.repr u s2 ->
    match record_cond (c, u, flag) pc (Lcond cond args s1 s2 :: tl) with
    | (_, _, changed) => changed
    end = true.
Proof.
  intros.
  rewrite record_cond_eq by exact H.
  simpl.
  reflexivity.
Qed.

End CoqLoad_043e386ff916.
