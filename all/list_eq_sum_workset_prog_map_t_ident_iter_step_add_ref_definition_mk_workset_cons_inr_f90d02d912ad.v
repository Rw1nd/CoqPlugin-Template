(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: iter_step_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f90d02d912ad.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma iter_step_cons :
  forall pm seen id rem,
    iter_step pm {| w_seen := seen; w_todo := id :: rem |} =
    @inr IS.t workset
      (add_ref_definition pm id {| w_seen := seen; w_todo := rem |}).
Proof.
  reflexivity.
Qed.

End CoqLoad_f90d02d912ad.
