(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_size_cont_zero_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc6f4a91a070.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_size_cont_zero_cases :
  forall k,
    size_cont k = 0%nat ->
    k = Kstop \/ exists optid f sp e k', k = Kcall optid f sp e k'.
Proof.
  intros k H.
  destruct k; simpl in H.
  - left; reflexivity.
  - exfalso; lia.
  - exfalso; lia.
  - right; eexists; eexists; eexists; eexists; eexists; reflexivity.
Qed.

End CoqLoad_cc6f4a91a070.
