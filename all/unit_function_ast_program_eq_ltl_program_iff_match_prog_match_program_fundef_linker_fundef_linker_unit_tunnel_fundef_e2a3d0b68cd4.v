(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_prog_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e2a3d0b68cd4.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_prog_iff:
  forall p tp,
    match_prog p tp <->
    match_program (fun ctx f tf => tf = Tunneling.tunnel_fundef f) eq p tp.
Proof.
  intros; unfold match_prog; split; trivial.
Qed.

End CoqLoad_e2a3d0b68cd4.
