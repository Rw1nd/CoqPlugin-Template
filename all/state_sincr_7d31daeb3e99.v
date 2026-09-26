(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sincr_refl_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d31daeb3e99.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sincr_refl_spec:
  forall s, sincr s s.
Proof.
  apply sincr_refl.
Qed.

End CoqLoad_7d31daeb3e99.
