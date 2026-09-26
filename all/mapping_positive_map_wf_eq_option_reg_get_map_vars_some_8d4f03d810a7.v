(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_map_wf_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8d4f03d810a7.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_map_wf_inj :
  forall (map : mapping) id1 id2 r,
    map_wf map ->
    (map_vars map) ! id1 = Some r ->
    (map_vars map) ! id2 = Some r ->
    id1 = id2.
Proof.
  intros map id1 id2 r Hwf Hget1 Hget2.
  destruct Hwf as [Hinj _].
  exact (Hinj id1 id2 r Hget1 Hget2).
Qed.

End CoqLoad_8d4f03d810a7.
