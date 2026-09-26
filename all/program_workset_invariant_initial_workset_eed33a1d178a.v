(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: initial_workset_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eed33a1d178a.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).

Lemma empty_workset_invariant :
  workset_invariant {| w_seen := IS.empty; w_todo := nil |}.
Proof.
  intros id H.
  inversion H.
Qed.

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

Lemma fold_left_add_workset_invariant :
  forall l w,
    workset_invariant w ->
    workset_invariant
      (List.fold_left (fun w id => add_workset id w) l w).
Proof.
  induction l as [|a l IH]; simpl; intros w Hinv.
  - exact Hinv.
  - apply IH.
    apply add_workset_invariant.
    exact Hinv.
Qed.


(* Extracted target lemma. *)
Lemma initial_workset_invariant :
  forall p,
    workset_invariant (initial_workset p).
Proof.
  intros p.
  unfold initial_workset.
  apply add_workset_invariant.
  apply fold_left_add_workset_invariant.
  apply empty_workset_invariant.
Qed.

End CoqLoad_eed33a1d178a.
