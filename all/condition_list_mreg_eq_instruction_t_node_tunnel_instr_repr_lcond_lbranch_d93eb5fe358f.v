(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_cond_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d93eb5fe358f.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.

Lemma tunnel_instr_cond_eq :
  forall u cond args s1 s2,
    U.repr u s1 = U.repr u s2 ->
    tunnel_instr u (Lcond cond args s1 s2) = Lbranch (U.repr u s1).
Proof.
  intros u cond args s1 s2 H.
  unfold tunnel_instr.
  rewrite H.
  destruct (peq (U.repr u s2) (U.repr u s2)) as [E|E].
  - reflexivity.
  - exfalso; apply E; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma tunnel_instr_cond_same :
  forall u cond args s,
    tunnel_instr u (Lcond cond args s s) = Lbranch (U.repr u s).
Proof.
  intros.
  apply tunnel_instr_cond_eq.
  reflexivity.
Qed.

End CoqLoad_d93eb5fe358f.
