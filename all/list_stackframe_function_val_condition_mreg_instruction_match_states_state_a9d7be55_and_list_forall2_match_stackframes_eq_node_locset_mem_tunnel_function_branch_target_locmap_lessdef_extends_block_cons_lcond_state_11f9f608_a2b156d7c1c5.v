(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_states_interm_cond_data
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a2b156d7c1c5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_match_states_interm_cond_data:
  forall s f sp cond args pc1 pc2 bb ls m ts tls tm,
    match_states
      (Block s f sp (Lcond cond args pc1 pc2 :: bb) ls m)
      (State ts (Tunneling.tunnel_function f) sp (branch_target f pc1) tls tm) ->
    list_forall2 match_stackframes s ts /\
    locmap_lessdef ls tls /\
    Mem.extends m tm /\
    branch_target f pc1 = branch_target f pc2.
Proof.
  intros s f sp cond args pc1 pc2 bb ls m ts tls tm H.
  inversion H; subst; auto.
Qed.

End CoqLoad_a2b156d7c1c5.
