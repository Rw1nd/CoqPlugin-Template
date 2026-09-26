(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d9aeef1e665.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_nextnode:
  forall pc i s,
    st_nextnode
      (match set_instr pc i s with
       | R _ s' _ => s'
       end) = st_nextnode s.
Proof.
  reflexivity.
Qed.

End CoqLoad_5d9aeef1e665.
