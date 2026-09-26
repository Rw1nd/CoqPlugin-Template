(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_workset_seen_self
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ba24c0b38b9b.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_workset_seen_self :
  forall w id,
    IS.In id (w_seen (add_workset id w)).
Proof.
  intros w id.
  unfold add_workset.
  destruct (IS.mem id (w_seen w)) eqn:Hmem.
  - apply IS.mem_2.
    exact Hmem.
  - apply IS.add_1.
    reflexivity.
Qed.

End CoqLoad_ba24c0b38b9b.
