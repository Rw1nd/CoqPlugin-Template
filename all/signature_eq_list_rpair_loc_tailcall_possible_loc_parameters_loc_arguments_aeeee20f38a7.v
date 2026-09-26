(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_tailcall_possible_loc_parameters_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aeeee20f38a7.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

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


(* Extracted target lemma. *)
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

End CoqLoad_aeeee20f38a7.
