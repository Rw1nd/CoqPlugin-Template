(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_count_gotos_def
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b64ba547aac.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_count_gotos_def:
  forall f pc,
    count_gotos f pc = proj1_sig (record_gotos_correct_1 f) pc.
Proof.
  reflexivity.
Qed.

End CoqLoad_3b64ba547aac.
