(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_function_code
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f4d0cc170470.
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

Lemma linz_transf_function_ok_inv :
  forall f tf,
    transf_function f = OK tf ->
    exists enum,
      enumerate f = OK enum /\
      tf =
      Linear.mkfunction (LTL.fn_sig f) (LTL.fn_stacksize f)
        (add_branch (LTL.fn_entrypoint f) (linearize_body f enum)).
Proof.
  intros f tf H.
  unfold transf_function in H.
  destruct (enumerate f) eqn:Henum; simpl in H; try discriminate.
  inversion H; subst.
  exists l.
  split; auto.
Qed.


(* Extracted target lemma. *)
Lemma linz_transf_function_code :
  forall f tf,
    transf_function f = OK tf ->
    exists enum,
      enumerate f = OK enum /\
      Linear.fn_code tf =
      add_branch (LTL.fn_entrypoint f) (linearize_body f enum).
Proof.
  intros f tf H.
  destruct (linz_transf_function_ok_inv f tf H) as [enum [Henum Heq]].
  exists enum.
  split; auto.
  rewrite Heq.
  reflexivity.
Qed.

End CoqLoad_f4d0cc170470.
