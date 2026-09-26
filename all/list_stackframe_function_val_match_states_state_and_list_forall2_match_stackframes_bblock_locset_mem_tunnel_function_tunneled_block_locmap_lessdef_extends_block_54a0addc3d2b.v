(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_states_block_data
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54a0addc3d2b.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_states_block_data:
  forall s f sp bb ls m ts tls tm,
    match_states
      (Block s f sp bb ls m)
      (Block ts (Tunneling.tunnel_function f) sp (tunneled_block f bb) tls tm) ->
    list_forall2 match_stackframes s ts /\
    locmap_lessdef ls tls /\
    Mem.extends m tm.
Proof.
  intros s f sp bb ls m ts tls tm H.
  inversion H; subst; auto.
Qed.

End CoqLoad_54a0addc3d2b.
