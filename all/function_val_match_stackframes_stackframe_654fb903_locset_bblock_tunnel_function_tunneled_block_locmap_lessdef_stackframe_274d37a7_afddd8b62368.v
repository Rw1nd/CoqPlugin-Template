(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_stackframes_data
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_afddd8b62368.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_stackframes_data:
  forall f sp ls bb tls,
    match_stackframes
      (Stackframe f sp ls bb)
      (Stackframe (Tunneling.tunnel_function f) sp tls (tunneled_block f bb)) ->
    locmap_lessdef ls tls.
Proof.
  intros f sp ls bb tls H.
  inversion H; subst; auto.
Qed.

End CoqLoad_afddd8b62368.
