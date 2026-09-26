(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: initstate_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_462ebad960c7.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma initstate_code:
  st_code initstate = PTree.empty instruction.
Proof.
  reflexivity.
Qed.

End CoqLoad_462ebad960c7.
