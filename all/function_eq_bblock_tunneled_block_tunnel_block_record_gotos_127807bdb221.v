(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_tunneled_block_def
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_127807bdb221.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_tunneled_block_def:
  forall f b,
    tunneled_block f b = Tunneling.tunnel_block (Tunneling.record_gotos f) b.
Proof.
  reflexivity.
Qed.

End CoqLoad_127807bdb221.
