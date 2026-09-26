(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinarg_loadstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2a02c31887e7.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinarg_loadstack:
  forall ctx chunk ofs,
    sbuiltinarg ctx (BA_loadstack chunk ofs) =
    BA_loadstack chunk (Ptrofs.add ofs (Ptrofs.repr (dstk ctx))).
Proof.
  reflexivity.
Qed.

End CoqLoad_2a02c31887e7.
