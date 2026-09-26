(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_match_states_block_stack_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61639fab30b3.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.

Lemma user_list_forall2_length:
  forall (A B : Type) (P : A -> B -> Prop) l1 l2,
    list_forall2 P l1 l2 ->
    length l1 = length l2.
Proof.
  intros A B P l1 l2 H.
  induction H; simpl; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_match_states_block_stack_length:
  forall s f sp bb ls m ts tls tm,
    match_states
      (Block s f sp bb ls m)
      (Block ts (Tunneling.tunnel_function f) sp (tunneled_block f bb) tls tm) ->
    length s = length ts.
Proof.
  intros s f sp bb ls m ts tls tm H.
  inversion H; subst.
  eapply user_list_forall2_length; eauto.
Qed.

End CoqLoad_61639fab30b3.
