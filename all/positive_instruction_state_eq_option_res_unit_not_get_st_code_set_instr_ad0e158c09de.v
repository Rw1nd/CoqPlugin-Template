(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_lookup_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad0e158c09de.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_lookup_other:
  forall pc1 pc2 i s,
    pc2 <> pc1 ->
    PTree.get pc2
      (st_code
         (match set_instr pc1 i s with
          | R _ s' _ => s'
          end)) = PTree.get pc2 (st_code s).
Proof.
  intros. unfold set_instr. simpl. apply PTree.gso. auto.
Qed.

End CoqLoad_ad0e158c09de.
