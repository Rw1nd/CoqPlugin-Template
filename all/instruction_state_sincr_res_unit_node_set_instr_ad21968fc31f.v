(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad21968fc31f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_sincr:
  forall pc i s,
    sincr s
      (match set_instr pc i s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (set_instr pc i s). assumption.
Qed.

End CoqLoad_ad21968fc31f.
