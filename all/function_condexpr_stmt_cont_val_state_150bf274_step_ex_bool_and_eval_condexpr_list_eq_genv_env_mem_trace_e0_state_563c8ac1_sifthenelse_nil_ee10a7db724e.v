(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: step_ifthenelse_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee10a7db724e.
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

Section StepLemmas.

Variable ge: genv.


(* Extracted target lemma. *)
Lemma step_ifthenelse_inv :
  forall f c s1 s2 k sp e m t st',
    step ge (State f (Sifthenelse c s1 s2) k sp e m) t st' ->
    exists b,
      eval_condexpr ge sp e m nil c b /\
      t = E0 /\
      st' = State f (if b then s1 else s2) k sp e m.
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End StepLemmas.
End CoqLoad_ee10a7db724e.
