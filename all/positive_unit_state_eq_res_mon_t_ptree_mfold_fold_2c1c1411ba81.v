(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ptree_mfold_state
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c1c1411ba81.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ptree_mfold_state:
  forall A (f: positive -> A -> mon unit) t s,
    match ptree_mfold f t s with
    | R _ s' _ => s'
    end =
    PTree.fold
      (fun s1 k v =>
         match f k v s1 with
         | R _ s2 _ => s2
         end) t s.
Proof.
  reflexivity.
Qed.

End CoqLoad_2c1c1411ba81.
