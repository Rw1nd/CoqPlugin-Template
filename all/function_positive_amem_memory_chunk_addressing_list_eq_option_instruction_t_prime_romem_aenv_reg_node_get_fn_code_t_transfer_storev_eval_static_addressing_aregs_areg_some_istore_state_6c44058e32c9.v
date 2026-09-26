(* Source: extracted_lemmas-gpt/compcert/compcert_36_backend_ValueAnalysis.v
   Target lemma: va_transfer_istore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c44058e32c9.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import Compopts AST Linking.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers Op RTL.

From compcert Require Import ValueDomain ValueAOp Liveness.

From compcert Require Import Axioms.

From compcert Require Import ValueAnalysis.


(* Extracted target lemma. *)
Lemma va_transfer_istore :
  forall f rm pc ae am chunk addr args src s,
    (f.(fn_code)) ! pc = Some (Istore chunk addr args src s) ->
    transfer f rm pc ae am =
    VA.State ae
      (storev chunk am (eval_static_addressing addr (aregs ae args))
         (areg ae src)).
Proof.
  intros. unfold transfer. rewrite H. reflexivity.
Qed.

End CoqLoad_6c44058e32c9.
