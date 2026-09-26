(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: fold_left_add_ref_init_data_seen_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d59cd8bf0282.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).

Lemma add_workset_seen_monotone :
  forall w id x,
    IS.In x (w_seen w) ->
    IS.In x (w_seen (add_workset id w)).
Proof.
  intros w id x Hx.
  unfold add_workset.
  destruct (IS.mem id (w_seen w)) eqn:Hmem.
  - exact Hx.
  - apply IS.add_2.
    exact Hx.
Qed.

Lemma add_ref_init_data_seen_monotone :
  forall i w x,
    IS.In x (w_seen w) ->
    IS.In x (w_seen (add_ref_init_data w i)).
Proof.
  destruct i; simpl; intros w x Hx; try exact Hx.
  apply add_workset_seen_monotone.
  exact Hx.
Qed.


(* Extracted target lemma. *)
Lemma fold_left_add_ref_init_data_seen_monotone :
  forall l w x,
    IS.In x (w_seen w) ->
    IS.In x (w_seen (List.fold_left add_ref_init_data l w)).
Proof.
  induction l as [|a l IH]; simpl; intros w x Hx.
  - exact Hx.
  - apply IH.
    apply add_ref_init_data_seen_monotone.
    exact Hx.
Qed.

End CoqLoad_d59cd8bf0282.
