(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: expand_cfg_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1ad0fc07b5ab.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma expand_cfg_eq:
  expand_cfg = Fixm size_fenv expand_cfg_rec.
Proof.
  reflexivity.
Qed.

End CoqLoad_1ad0fc07b5ab.
