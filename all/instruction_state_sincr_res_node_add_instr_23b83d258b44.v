(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_23b83d258b44.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_sincr:
  forall i s,
    sincr s
      (match add_instr i s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (add_instr i s). assumption.
Qed.

End CoqLoad_23b83d258b44.
