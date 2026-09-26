(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sreg_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3cd7f7802672.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sreg_unfold:
  forall ctx r,
    sreg ctx r = shiftpos r (dreg ctx).
Proof.
  reflexivity.
Qed.

End CoqLoad_3cd7f7802672.
