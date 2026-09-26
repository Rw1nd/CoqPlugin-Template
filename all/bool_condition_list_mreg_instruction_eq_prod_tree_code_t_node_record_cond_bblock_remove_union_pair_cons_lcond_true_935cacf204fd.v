(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: record_cond_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_935cacf204fd.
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
Lemma record_cond_same :
  forall c u flag pc cond args tl,
    record_cond (c, u, flag) pc (Lcond cond args pc pc :: tl) =
    (PTree.remove pc c, U.union u pc pc, true).
Proof.
  intros.
  apply record_cond_eq.
  reflexivity.
Qed.

End CoqLoad_935cacf204fd.
