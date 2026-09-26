(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_instruction_seen_of_ref
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90c257d3e0c7.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).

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

Lemma addlist_workset_seen_monotone :
  forall l w x,
    IS.In x (w_seen w) ->
    IS.In x (w_seen (addlist_workset l w)).
Proof.
  induction l as [|a l IH]; simpl; intros w x Hx.
  - exact Hx.
  - apply IH.
    apply add_workset_seen_monotone.
    exact Hx.
Qed.

Lemma addlist_workset_seen_of_list :
  forall l w x,
    List.In x l ->
    IS.In x (w_seen (addlist_workset l w)).
Proof.
  induction l as [|a l IH]; simpl; intros w x HIn.
  - inversion HIn.
  - destruct HIn as [HIn | HIn].
    + subst x.
      eapply addlist_workset_seen_monotone.
      apply add_workset_seen_self.
    + apply IH with (w := add_workset a w).
      exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma add_ref_instruction_seen_of_ref :
  forall w pc i id,
    List.In id (ref_instruction i) ->
    IS.In id (w_seen (add_ref_instruction w pc i)).
Proof.
  intros w pc i id HIn.
  unfold add_ref_instruction.
  apply addlist_workset_seen_of_list.
  exact HIn.
Qed.

End CoqLoad_90c257d3e0c7.
