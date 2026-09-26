(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: ref_instruction_Icall_reg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_318a27787f91.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma ref_instruction_Icall_reg :
  forall sg r args res succ,
    ref_instruction (Icall sg (inl r) args res succ) = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_318a27787f91.
