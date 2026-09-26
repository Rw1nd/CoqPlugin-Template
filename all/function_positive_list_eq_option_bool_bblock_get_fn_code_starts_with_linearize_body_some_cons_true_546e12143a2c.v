(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_body_head_starts_with
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_546e12143a2c.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Maps Ordered Errors Lattice Kildall.

From compcert Require Import AST Op Locations LTL Linear.

From compcert Require Import Linearize.

From Coq Require Import List String.

Import Linearize.

Import ListNotations.

Definition linz_linear_is_label (i : Linear.instruction) : bool :=
  match i with
  | Linear.Llabel _ => true
  | _ => false
  end.

Lemma linz_starts_with_label_eq :
  forall lbl k,
    starts_with lbl (Linear.Llabel lbl :: k) = true.
Proof.
  intros lbl k.
  simpl.
  destruct (peq lbl lbl).
  - reflexivity.
  - contradiction n; reflexivity.
Qed.

Lemma linz_linearize_body_cons_some :
  forall f pc b enum,
    (LTL.fn_code f) ! pc = Some b ->
    linearize_body f (pc :: enum) =
    Linear.Llabel pc :: linearize_block b (linearize_body f enum).
Proof.
  intros f pc b enum H.
  unfold linearize_body.
  rewrite list_fold_right_eq.
  unfold linearize_node.
  destruct ((LTL.fn_code f) ! pc) as [b'|] eqn:Heq.
  - inversion H; subst. reflexivity.
  - discriminate H.
Qed.


(* Extracted target lemma. *)
Lemma linz_linearize_body_head_starts_with :
  forall f pc b enum,
    (LTL.fn_code f) ! pc = Some b ->
    starts_with pc (linearize_body f (pc :: enum)) = true.
Proof.
  intros f pc b enum H.
  rewrite (linz_linearize_body_cons_some f pc b enum H).
  apply linz_starts_with_label_eq.
Qed.

End CoqLoad_546e12143a2c.
