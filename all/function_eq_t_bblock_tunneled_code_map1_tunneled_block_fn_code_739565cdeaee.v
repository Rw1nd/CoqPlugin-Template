(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_tunneled_code_def
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_739565cdeaee.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_tunneled_code_def:
  forall f,
    tunneled_code f = PTree.map1 (tunneled_block f) (fn_code f).
Proof.
  reflexivity.
Qed.

End CoqLoad_739565cdeaee.
