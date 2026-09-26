(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_instruction_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d1ad2747022.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_ref_instruction_eq :
  forall w pc i,
    add_ref_instruction w pc i = addlist_workset (ref_instruction i) w.
Proof.
  reflexivity.
Qed.

End CoqLoad_5d1ad2747022.
