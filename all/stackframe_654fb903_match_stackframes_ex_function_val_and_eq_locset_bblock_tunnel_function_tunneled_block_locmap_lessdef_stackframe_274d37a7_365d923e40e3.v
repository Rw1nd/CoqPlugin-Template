(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_stackframes_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_365d923e40e3.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_stackframes_inv:
  forall sf tf,
    match_stackframes sf tf ->
    exists f sp ls bb tls,
      sf = Stackframe f sp ls bb /\
      tf = Stackframe (Tunneling.tunnel_function f) sp tls (tunneled_block f bb) /\
      locmap_lessdef ls tls.
Proof.
  intros sf tf H.
  inversion H; subst.
  eexists; eexists; eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_365d923e40e3.
