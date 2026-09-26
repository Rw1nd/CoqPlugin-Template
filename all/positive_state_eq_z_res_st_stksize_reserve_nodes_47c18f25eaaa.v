(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: reserve_nodes_stksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47c18f25eaaa.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma reserve_nodes_stksize:
  forall n s,
    st_stksize
      (match reserve_nodes n s with
       | R _ s' _ => s'
       end) = st_stksize s.
Proof.
  reflexivity.
Qed.

End CoqLoad_47c18f25eaaa.
