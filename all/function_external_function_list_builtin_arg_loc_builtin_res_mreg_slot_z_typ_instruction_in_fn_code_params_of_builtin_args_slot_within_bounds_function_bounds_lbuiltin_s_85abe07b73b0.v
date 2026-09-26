(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: function_bounds_builtin_arg_bound_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85abe07b73b0.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.

Lemma slots_of_locs_complete_user:
  forall l sl ofs ty,
    In (S sl ofs ty) l ->
    In (sl, ofs, ty) (slots_of_locs l).
Proof.
  induction l as [| a l IH]; simpl; intros sl ofs ty H.
  - contradiction.
  - destruct a as [r | sl0 ofs0 ty0].
    + apply IH.
      destruct H as [Heq | Hin].
      * inversion Heq.
      * exact Hin.
    + destruct H as [H | H].
      * inversion H; subst.
        simpl.
        left; reflexivity.
      * simpl.
        right.
        apply IH; exact H.
Qed.

Lemma slots_of_instr_builtin_arg_complete_user:
  forall ef args res sl ofs ty,
    In (S sl ofs ty) (params_of_builtin_args args) ->
    In (sl, ofs, ty) (slots_of_instr (Lbuiltin ef args res)).
Proof.
  intros ef args res sl ofs ty H.
  simpl.
  apply slots_of_locs_complete_user.
  exact H.
Qed.

Lemma fold_left_max_acc_user:
  forall A (valu : A -> Z) l acc,
    acc <= fold_left (fun m x => Z.max m (valu x)) l acc.
Proof.
  intros A valu l.
  induction l as [| x l IH]; simpl; intros acc.
  - apply Z.le_refl.
  - eapply Z.le_trans.
    + apply Z.le_max_l.
    + apply IH.
Qed.

Lemma fold_left_max_member_user:
  forall A (valu : A -> Z) l acc x,
    In x l ->
    valu x <= fold_left (fun m y => Z.max m (valu y)) l acc.
Proof.
  intros A valu l.
  induction l as [| a l IH]; simpl; intros acc x HIn.
  - contradiction.
  - destruct HIn as [HIn | HIn].
    + subst a.
      eapply Z.le_trans.
      * apply Z.le_max_r.
      * apply fold_left_max_acc_user.
    + apply IH.
      exact HIn.
Qed.

Lemma max_over_list_in_user:
  forall A (valu : A -> Z) l x,
    In x l ->
    valu x <= max_over_list valu l.
Proof.
  intros A valu l x HIn.
  unfold max_over_list.
  apply fold_left_max_member_user.
  exact HIn.
Qed.

Lemma max_over_slots_of_instr_in_user:
  forall valu i s,
    In s (slots_of_instr i) ->
    valu s <= max_over_slots_of_instr valu i.
Proof.
  intros valu i s HIn.
  unfold max_over_slots_of_instr.
  apply max_over_list_in_user.
  exact HIn.
Qed.

Lemma max_over_instrs_in_user:
  forall f valu i,
    In i f.(fn_code) ->
    valu i <= max_over_instrs f valu.
Proof.
  intros f valu i HIn.
  unfold max_over_instrs.
  apply max_over_list_in_user.
  exact HIn.
Qed.

Lemma max_over_slots_of_funct_in_user:
  forall f valu i s,
    In i f.(fn_code) ->
    In s (slots_of_instr i) ->
    valu s <= max_over_slots_of_funct f valu.
Proof.
  intros f valu i s HInI HInS.
  unfold max_over_slots_of_funct.
  eapply Z.le_trans.
  - apply max_over_slots_of_instr_in_user.
    exact HInS.
  - apply max_over_instrs_in_user.
    exact HInI.
Qed.

Lemma function_bounds_bound_local_eq_user:
  forall f,
    bound_local (function_bounds f) =
    max_over_slots_of_funct f local_slot.
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

Lemma function_bounds_bound_outgoing_eq_user:
  forall f,
    bound_outgoing (function_bounds f) =
    Z.max (max_over_instrs f outgoing_space)
          (max_over_slots_of_funct f outgoing_slot).
Proof.
  intros f.
  unfold function_bounds.
  simpl.
  reflexivity.
Qed.

Lemma function_bounds_local_slot_bound_user:
  forall f i ofs ty,
    In i f.(fn_code) ->
    In (Local, ofs, ty) (slots_of_instr i) ->
    ofs + typesize ty <= bound_local (function_bounds f).
Proof.
  intros f i ofs ty HInI HInS.
  rewrite function_bounds_bound_local_eq_user.
  change (local_slot (Local, ofs, ty) <= max_over_slots_of_funct f local_slot).
  apply max_over_slots_of_funct_in_user with (i := i); auto.
Qed.

Lemma function_bounds_outgoing_slot_bound_user:
  forall f i ofs ty,
    In i f.(fn_code) ->
    In (Outgoing, ofs, ty) (slots_of_instr i) ->
    ofs + typesize ty <= bound_outgoing (function_bounds f).
Proof.
  intros f i ofs ty HInI HInS.
  rewrite function_bounds_bound_outgoing_eq_user.
  change
    (outgoing_slot (Outgoing, ofs, ty) <=
     Z.max (max_over_instrs f outgoing_space)
           (max_over_slots_of_funct f outgoing_slot)).
  eapply Z.le_trans.
  - apply max_over_slots_of_funct_in_user with
          (valu := outgoing_slot) (i := i) (s := (Outgoing, ofs, ty));
      [exact HInI | exact HInS].
  - apply Z.le_max_r.
Qed.

Lemma function_bounds_slot_bound_user:
  forall f i sl ofs ty,
    In i f.(fn_code) ->
    In (sl, ofs, ty) (slots_of_instr i) ->
    slot_within_bounds (function_bounds f) sl ofs ty.
Proof.
  intros f i sl ofs ty HInI HInS.
  destruct sl; simpl.
  - eapply function_bounds_local_slot_bound_user; eauto.
  - exact I.
  - eapply function_bounds_outgoing_slot_bound_user; eauto.
Qed.


(* Extracted target lemma. *)
Lemma function_bounds_builtin_arg_bound_user:
  forall f ef args res sl ofs ty,
    In (Lbuiltin ef args res) f.(fn_code) ->
    In (S sl ofs ty) (params_of_builtin_args args) ->
    slot_within_bounds (function_bounds f) sl ofs ty.
Proof.
  intros f ef args res sl ofs ty HInI HInA.
  eapply function_bounds_slot_bound_user with (i := Lbuiltin ef args res).
  - exact HInI.
  - apply slots_of_instr_builtin_arg_complete_user.
    exact HInA.
Qed.

End CoqLoad_85abe07b73b0.
