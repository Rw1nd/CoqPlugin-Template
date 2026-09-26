(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: inline_return_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a30321712dfc.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma inline_return_none:
  forall ctx retpc retreg,
    inline_return ctx None (retpc, retreg) = Inop retpc.
Proof.
  reflexivity.
Qed.

End CoqLoad_a30321712dfc.
