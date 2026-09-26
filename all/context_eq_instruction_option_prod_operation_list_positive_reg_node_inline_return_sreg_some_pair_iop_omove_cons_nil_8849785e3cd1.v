(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: inline_return_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8849785e3cd1.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma inline_return_some:
  forall ctx r retpc retreg,
    inline_return ctx (Some r) (retpc, retreg) =
    Iop Omove (sreg ctx r :: nil) retreg retpc.
Proof.
  reflexivity.
Qed.

End CoqLoad_8849785e3cd1.
