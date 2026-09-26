(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_moves_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0cd3861b9e0.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_moves_sincr:
  forall srcs dsts succ s,
    sincr s
      (match add_moves srcs dsts succ s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (add_moves srcs dsts succ s). assumption.
Qed.

End CoqLoad_c0cd3861b9e0.
