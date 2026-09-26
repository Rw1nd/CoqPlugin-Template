(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_globvar_seen_of_addrof
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29a74c0a6031.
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

Lemma add_ref_init_data_addrof :
  forall w id ofs,
    add_ref_init_data w (Init_addrof id ofs) = add_workset id w.
Proof.
  reflexivity.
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

Lemma fold_left_add_ref_init_data_seen_of_addrof :
  forall l w id ofs,
    List.In (Init_addrof id ofs) l ->
    IS.In id (w_seen (List.fold_left add_ref_init_data l w)).
Proof.
  induction l as [|a l IH]; simpl; intros w id ofs HIn.
  - inversion HIn.
  - destruct HIn as [HIn | HIn].
    + symmetry in HIn.
      subst a.
      eapply fold_left_add_ref_init_data_seen_monotone.
      rewrite add_ref_init_data_addrof.
      apply add_workset_seen_self.
    + apply IH with (w := add_ref_init_data w a) (ofs := ofs).
      exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma add_ref_globvar_seen_of_addrof :
  forall gv w id ofs,
    List.In (Init_addrof id ofs) (gvar_init gv) ->
    IS.In id (w_seen (add_ref_globvar gv w)).
Proof.
  intros gv w id ofs HIn.
  unfold add_ref_globvar.
  apply fold_left_add_ref_init_data_seen_of_addrof
    with (l := gvar_init gv) (w := w) (id := id) (ofs := ofs).
  exact HIn.
Qed.

End CoqLoad_29a74c0a6031.
