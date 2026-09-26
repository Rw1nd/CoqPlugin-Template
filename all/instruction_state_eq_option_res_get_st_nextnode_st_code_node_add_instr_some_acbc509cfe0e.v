(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_instr_lookup_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_acbc509cfe0e.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_instr_lookup_same:
  forall i s,
    PTree.get (st_nextnode s)
      (st_code
         (match add_instr i s with
          | R _ s' _ => s'
          end)) = Some i.
Proof.
  intros. unfold add_instr. simpl. apply PTree.gss.
Qed.

End CoqLoad_acbc509cfe0e.
