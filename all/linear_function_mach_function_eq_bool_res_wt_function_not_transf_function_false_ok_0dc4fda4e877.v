(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transf_function_not_wt_not_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0dc4fda4e877.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.

Lemma transf_function_ok_wt :
  forall f tf,
    transf_function f = OK tf ->
    wt_function f = true.
Proof.
  intros f tf H.
  unfold transf_function in H.
  remember (make_env (function_bounds f)) as fe eqn:Hfe.
  destruct (negb (wt_function f)) eqn:Hn; simpl in H; try discriminate.
  destruct (zlt Ptrofs.max_unsigned (fe_size fe)) eqn:Hz; simpl in H; try discriminate.
  destruct (wt_function f) eqn:Hwt.
  - reflexivity.
  - simpl in Hn. discriminate.
Qed.


(* Extracted target lemma. *)
Lemma transf_function_not_wt_not_ok :
  forall f tf,
    wt_function f = false ->
    transf_function f <> OK tf.
Proof.
  intros f tf Hwt Hok.
  pose proof (transf_function_ok_wt _ _ Hok) as H.
  rewrite Hwt in H.
  discriminate.
Qed.

End CoqLoad_0dc4fda4e877.
