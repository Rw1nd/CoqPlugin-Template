(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_not_tailcall_possible_iff_exists_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8cf97ec7bf64.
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

Lemma user_forallb_registers_false_iff_exists_stack :
  forall (l: list loc),
  List.forallb
    (fun x =>
       match x with
       | R _ => true
       | S _ _ _ => false
       end) l = false <->
  exists sl ofs ty, In (S sl ofs ty) l.
Proof.
  induction l as [|a l IH]; simpl.
  - split.
    + discriminate.
    + intros (sl & ofs & ty & H). contradiction.
  - destruct a as [r | sl ofs ty].
    + rewrite IH. split.
      * intros (sl' & ofs' & ty' & H).
        exists sl', ofs', ty'. right. exact H.
      * intros (sl' & ofs' & ty' & H).
        destruct H as [H | H].
        -- inversion H.
        -- exists sl', ofs', ty'. exact H.
    + split.
      * intros _. exists sl, ofs, ty. left. reflexivity.
      * intros _. reflexivity.
Qed.

Lemma user_tailcall_is_possible_spec :
  forall sg,
  tailcall_is_possible sg = true <-> tailcall_possible sg.
Proof.
  intro sg.
  unfold tailcall_is_possible, tailcall_possible.
  apply user_forallb_registers_true_iff.
Qed.

Lemma user_tailcall_is_possible_false_iff_exists_stack :
  forall sg,
  tailcall_is_possible sg = false <->
  exists sl ofs ty, In (S sl ofs ty) (regs_of_rpairs (loc_arguments sg)).
Proof.
  intro sg.
  unfold tailcall_is_possible.
  apply user_forallb_registers_false_iff_exists_stack.
Qed.


(* Extracted target lemma. *)
Lemma user_not_tailcall_possible_iff_exists_stack :
  forall sg,
  ~ tailcall_possible sg <->
  exists sl ofs ty, In (S sl ofs ty) (regs_of_rpairs (loc_arguments sg)).
Proof.
  intro sg.
  split.
  - intro Hnot.
    destruct (tailcall_is_possible sg) eqn:Htc.
    + exfalso.
      apply Hnot.
      apply (proj1 (user_tailcall_is_possible_spec sg)).
      exact Htc.
    + apply (proj1 (user_tailcall_is_possible_false_iff_exists_stack sg)).
      exact Htc.
  - intros (sl & ofs & ty & Hin) Htc.
    specialize (Htc (S sl ofs ty) Hin).
    exact Htc.
Qed.

End CoqLoad_8cf97ec7bf64.
