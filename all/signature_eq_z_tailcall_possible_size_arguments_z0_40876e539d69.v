(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_tailcall_possible_size_arguments_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_40876e539d69.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_max_outgoing_2_all_registers_id :
  forall accu rp,
  (forall l, In l (regs_of_rpair rp) ->
     match l with
     | R _ => True
     | S _ _ _ => False
     end) ->
  max_outgoing_2 accu rp = accu.
Proof.
  intros accu rp H.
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

Lemma user_fold_left_max_outgoing_2_all_registers_id :
  forall (l: list (rpair loc)) accu,
  (forall x, In x (regs_of_rpairs l) ->
     match x with
     | R _ => True
     | S _ _ _ => False
     end) ->
  List.fold_left max_outgoing_2 l accu = accu.
Proof.
  induction l as [|rp l IH]; intros accu H; simpl.
  - reflexivity.
  - rewrite user_max_outgoing_2_all_registers_id with (rp := rp) (accu := accu).
    + apply IH.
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
Lemma user_tailcall_possible_size_arguments_zero :
  forall s, tailcall_possible s -> size_arguments s = 0.
Proof.
  intros s H.
  unfold size_arguments.
  apply user_fold_left_max_outgoing_2_all_registers_id.
  exact H.
Qed.

End CoqLoad_40876e539d69.
