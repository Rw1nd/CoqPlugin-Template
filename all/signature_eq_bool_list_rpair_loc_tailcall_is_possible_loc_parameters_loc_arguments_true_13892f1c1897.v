(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_tailcall_is_possible_loc_parameters_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13892f1c1897.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_forallb_registers_true_iff :
  forall (l: list loc),
  List.forallb
    (fun x =>
       match x with
       | R _ => true
       | S _ _ _ => false
       end) l = true <->
  forall x, In x l -> match x with
                     | R _ => True
                     | S _ _ _ => False
                     end.
Proof.
  induction l as [|a l IH]; simpl.
  - split.
    + intros _. intros x H. contradiction.
    + intros _. reflexivity.
  - destruct a as [r | sl ofs ty].
    + rewrite IH. split.
      * intros H x Hx.
        destruct Hx as [Hx | Hx].
        -- subst x. exact I.
        -- apply H. exact Hx.
      * intros H x Hx.
        apply H. right. exact Hx.
    + split.
      * discriminate.
      * intros H. exfalso.
        exact (H (S sl ofs ty) (or_introl eq_refl)).
Qed.

Lemma user_tailcall_is_possible_spec :
  forall sg,
  tailcall_is_possible sg = true <-> tailcall_possible sg.
Proof.
  intro sg.
  unfold tailcall_is_possible, tailcall_possible.
  apply user_forallb_registers_true_iff.
Qed.

Lemma user_map_rpair_parameter_of_argument_all_registers_id :
  forall rp,
  (forall l, In l (regs_of_rpair rp) ->
     match l with
     | R _ => True
     | S _ _ _ => False
     end) ->
  map_rpair parameter_of_argument rp = rp.
Proof.
  intros rp H.
  destruct rp as [l | l1 l2].
  - specialize (H l (or_introl eq_refl)).
    destruct l as [r | sl ofs ty]; simpl in *; auto; contradiction.
  - assert (H1:
      match l1 with
      | R _ => True
      | S _ _ _ => False
      end).
    { apply H. simpl. left. reflexivity. }
    assert (H2:
      match l2 with
      | R _ => True
      | S _ _ _ => False
      end).
    { apply H. simpl. right. left. reflexivity. }
    destruct l1 as [r1 | sl1 ofs1 ty1]; simpl in *; try contradiction.
    destruct l2 as [r2 | sl2 ofs2 ty2]; simpl in *; try contradiction.
    reflexivity.
Qed.

Lemma user_map_parameter_of_argument_all_registers_id :
  forall (l: list (rpair loc)),
  (forall x, In x (regs_of_rpairs l) ->
     match x with
     | R _ => True
     | S _ _ _ => False
     end) ->
  List.map (map_rpair parameter_of_argument) l = l.
Proof.
  induction l as [|rp l IH]; intros H; simpl.
  - reflexivity.
  - rewrite user_map_rpair_parameter_of_argument_all_registers_id with (rp := rp).
    + f_equal.
      apply IH.
      intros x Hx.
      apply H.
      apply in_or_app.
      right.
      exact Hx.
    + intros x Hx.
      apply H.
      apply in_or_app.
      left.
      exact Hx.
Qed.

Lemma user_tailcall_possible_loc_parameters_id :
  forall s,
  tailcall_possible s ->
  loc_parameters s = loc_arguments s.
Proof.
  intros s H.
  unfold loc_parameters.
  apply user_map_parameter_of_argument_all_registers_id.
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma user_tailcall_is_possible_loc_parameters_id :
  forall s,
  tailcall_is_possible s = true ->
  loc_parameters s = loc_arguments s.
Proof.
  intros s H.
  apply user_tailcall_possible_loc_parameters_id.
  apply (proj1 (user_tailcall_is_possible_spec s)).
  exact H.
Qed.

End CoqLoad_13892f1c1897.
