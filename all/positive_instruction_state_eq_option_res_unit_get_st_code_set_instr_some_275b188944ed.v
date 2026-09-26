(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_lookup_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_275b188944ed.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_lookup_same:
  forall pc i s,
    PTree.get pc
      (st_code
         (match set_instr pc i s with
          | R _ s' _ => s'
          end)) = Some i.
Proof.
  intros. unfold set_instr. simpl. apply PTree.gss.
Qed.

End CoqLoad_275b188944ed.
