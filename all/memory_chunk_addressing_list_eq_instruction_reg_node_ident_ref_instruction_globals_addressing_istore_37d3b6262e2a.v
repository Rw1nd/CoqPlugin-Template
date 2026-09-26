(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: ref_instruction_Istore
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37d3b6262e2a.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma ref_instruction_Istore :
  forall chunk addr args src succ,
    ref_instruction (Istore chunk addr args src succ) =
    globals_addressing addr.
Proof.
  reflexivity.
Qed.

End CoqLoad_37d3b6262e2a.
