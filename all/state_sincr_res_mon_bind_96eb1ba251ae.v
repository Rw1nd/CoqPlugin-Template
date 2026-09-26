(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: bind_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_96eb1ba251ae.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma bind_sincr:
  forall A B (x: mon A) (f: A -> mon B) s,
    sincr s
      (match bind x f s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (bind x f s). assumption.
Qed.

End CoqLoad_96eb1ba251ae.
