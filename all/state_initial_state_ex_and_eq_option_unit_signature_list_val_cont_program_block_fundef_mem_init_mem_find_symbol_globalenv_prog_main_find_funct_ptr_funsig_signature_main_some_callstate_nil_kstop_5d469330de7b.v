(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: initial_state_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d469330de7b.
Require Import Recdef.

From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Events.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Cminor.

From compcert Require Import Op.

From compcert Require Import Globalenvs.

From compcert Require Import Smallstep.

From compcert.backend Require Import CminorSel.

Require Import List.

Import ListNotations.

Section EvalLemmas.

Variable ge: genv.

Variable sp: val.

Variable e: env.

Variable m: mem.

End EvalLemmas.


(* Extracted target lemma. *)
Lemma initial_state_inv :
  forall p st,
    initial_state p st ->
    exists b, exists f, exists m0,
      Genv.init_mem p = Some m0 /\
      Genv.find_symbol (Genv.globalenv p) (prog_main p) = Some b /\
      Genv.find_funct_ptr (Genv.globalenv p) b = Some f /\
      funsig f = signature_main /\
      st = Callstate f nil Kstop m0.
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End CoqLoad_5d469330de7b.
