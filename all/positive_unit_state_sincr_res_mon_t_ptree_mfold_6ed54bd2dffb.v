(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ptree_mfold_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6ed54bd2dffb.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ptree_mfold_sincr:
  forall A (f: positive -> A -> mon unit) t s,
    sincr s
      (match ptree_mfold f t s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (ptree_mfold f t s). assumption.
Qed.

End CoqLoad_6ed54bd2dffb.
