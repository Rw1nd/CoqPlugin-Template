(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinres_BR_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9ebd60ea855d.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinres_BR_none:
  forall ctx,
    sbuiltinres ctx BR_none = BR_none.
Proof.
  reflexivity.
Qed.

End CoqLoad_9ebd60ea855d.
