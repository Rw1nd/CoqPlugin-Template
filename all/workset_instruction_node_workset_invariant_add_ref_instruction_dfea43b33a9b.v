(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_instruction_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dfea43b33a9b.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).

Lemma add_workset_invariant :
  forall w id,
    workset_invariant w ->
    workset_invariant (add_workset id w).
Proof.
  intros w id Hinv x Hx.
  unfold add_workset in *.
  destruct (IS.mem id (w_seen w)) eqn:Hmem.
  - simpl in Hx.
    apply Hinv.
    exact Hx.
  - simpl in Hx.
    destruct Hx as [Hx | Hx].
    + subst x.
      apply IS.add_1.
      reflexivity.
    + apply IS.add_2.
      apply Hinv.
      exact Hx.
Qed.

Lemma addlist_workset_invariant :
  forall l w,
    workset_invariant w ->
    workset_invariant (addlist_workset l w).
Proof.
  induction l as [|a l IH]; simpl; intros w Hinv.
  - exact Hinv.
  - apply IH.
    apply add_workset_invariant.
    exact Hinv.
Qed.


(* Extracted target lemma. *)
Lemma add_ref_instruction_invariant :
  forall w pc i,
    workset_invariant w ->
    workset_invariant (add_ref_instruction w pc i).
Proof.
  intros w pc i Hinv.
  unfold add_ref_instruction.
  apply addlist_workset_invariant.
  exact Hinv.
Qed.

End CoqLoad_dfea43b33a9b.
