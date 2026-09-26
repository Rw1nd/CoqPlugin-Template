(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: expand_cfg_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_470f4306dd38.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma expand_cfg_sincr:
  forall fenv ctx f s,
    sincr s
      (match expand_cfg fenv ctx f s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (expand_cfg fenv ctx f s). assumption.
Qed.

End CoqLoad_470f4306dd38.
