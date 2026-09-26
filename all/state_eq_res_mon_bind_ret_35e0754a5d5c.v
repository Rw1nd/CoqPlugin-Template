(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: mon_bind_right_identity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35e0754a5d5c.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma mon_bind_right_identity:
  forall A (m: mon A) s,
    bind m ret s = m s.
Proof.
  intros.
  unfold bind, ret.
  destruct (m s) as [x s' I].
  simpl.
  f_equal.
  apply proof_irrelevance.
Qed.

End CoqLoad_35e0754a5d5c.
