(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_tr_cont_Kcall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_551108f64721.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_tr_cont_Kcall_inv :
  forall (c : RTL.code) (map : mapping) optid (f : CminorSel.function) sp e k
         nd nexits ngoto nret rret cs,
    tr_cont c map (Kcall optid f sp e k) nd nexits ngoto nret rret cs ->
    nd = nret /\
    nexits = nil /\
    c ! nret = Some (Ireturn rret) /\
    match_stacks (Kcall optid f sp e k) cs.
Proof.
  intros c map optid f sp e k nd nexits ngoto nret rret cs H.
  inversion H; subst.
  repeat split; auto.
Qed.

End CoqLoad_551108f64721.
