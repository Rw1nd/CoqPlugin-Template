(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_map_wf_disj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93f89d2bdd88.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_map_wf_disj :
  forall (map : mapping) id r,
    map_wf map ->
    (map_vars map) ! id = Some r ->
    In r (map_letvars map) ->
    False.
Proof.
  intros map id r Hwf Hget Hin.
  destruct Hwf as [_ Hdisj].
  eapply Hdisj; eauto.
Qed.

End CoqLoad_93f89d2bdd88.
