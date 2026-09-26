(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_states_state_data
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d1d627eab31.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_states_state_data:
  forall s f sp pc ls m ts tls tm,
    match_states
      (State s f sp pc ls m)
      (State ts (Tunneling.tunnel_function f) sp (branch_target f pc) tls tm) ->
    list_forall2 match_stackframes s ts /\
    locmap_lessdef ls tls /\
    Mem.extends m tm.
Proof.
  intros s f sp pc ls m ts tls tm H.
  inversion H; subst; auto.
Qed.

End CoqLoad_9d1d627eab31.
