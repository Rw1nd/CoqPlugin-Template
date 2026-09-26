(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_label_some_suffix
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f6240da2f22.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.

Lemma Linear_is_label_true :
  forall lbl i,
    Linear.is_label lbl i = true ->
    i = Linear.Llabel lbl.
Proof.
  intros lbl i H.
  destruct i; simpl in H; try discriminate.
  destruct (peq lbl l); congruence.
Qed.


(* Extracted target lemma. *)
Lemma Linear_find_label_some_suffix :
  forall lbl c c',
    Linear.find_label lbl c = Some c' ->
    exists c1, c = c1 ++ Linear.Llabel lbl :: c'.
Proof.
  intros lbl c.
  induction c as [|i c IH]; intros c' H.
  - simpl in H. discriminate.
  - simpl in H.
    destruct (Linear.is_label lbl i) eqn:Hi.
    + inversion H; subst. clear H.
      apply Linear_is_label_true in Hi. subst.
      exists nil. reflexivity.
    + apply IH in H.
      destruct H as [c1 H].
      exists (i :: c1). simpl. congruence.
Qed.

End CoqLoad_5f6240da2f22.
