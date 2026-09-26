(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sregs_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0da232064c18.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sregs_cons:
  forall ctx r rl,
    sregs ctx (r :: rl) = sreg ctx r :: sregs ctx rl.
Proof.
  reflexivity.
Qed.

End CoqLoad_0da232064c18.
