(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinarg_addrstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06a9254daab9.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinarg_addrstack:
  forall ctx ofs,
    sbuiltinarg ctx (BA_addrstack ofs) =
    BA_addrstack (Ptrofs.add ofs (Ptrofs.repr (dstk ctx))).
Proof.
  reflexivity.
Qed.

End CoqLoad_06a9254daab9.
