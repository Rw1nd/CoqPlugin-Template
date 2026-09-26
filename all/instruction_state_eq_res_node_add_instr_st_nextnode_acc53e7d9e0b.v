(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_acc53e7d9e0b.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_value:
  forall i s,
    match add_instr i s with
    | R x _ _ => x
    end = st_nextnode s.
Proof.
  reflexivity.
Qed.

End CoqLoad_acc53e7d9e0b.
