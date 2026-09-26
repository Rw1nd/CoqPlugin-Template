(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_map_wf_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cb7df2ad48c1.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_map_wf_intro :
  forall (map : mapping),
    (forall id1 id2 r,
        (map_vars map) ! id1 = Some r ->
        (map_vars map) ! id2 = Some r ->
        id1 = id2) ->
    (forall id r,
        (map_vars map) ! id = Some r ->
        In r (map_letvars map) ->
        False) ->
    map_wf map.
Proof.
  intros.
  constructor; auto.
Qed.

End CoqLoad_cb7df2ad48c1.
