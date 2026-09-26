(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: ref_instruction_Iload
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_224041d47b2d.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma ref_instruction_Iload :
  forall chunk addr args dst succ,
    ref_instruction (Iload chunk addr args dst succ) =
    globals_addressing addr.
Proof.
  reflexivity.
Qed.

End CoqLoad_224041d47b2d.
