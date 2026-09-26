(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_lookup_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5a9ff9a371cd.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_lookup_other:
  forall i s pc,
    pc <> st_nextnode s ->
    PTree.get pc
      (st_code
         (match add_instr i s with
          | R _ s' _ => s'
          end)) = PTree.get pc (st_code s).
Proof.
  intros. unfold add_instr. simpl. apply PTree.gso. auto.
Qed.

End CoqLoad_5a9ff9a371cd.
