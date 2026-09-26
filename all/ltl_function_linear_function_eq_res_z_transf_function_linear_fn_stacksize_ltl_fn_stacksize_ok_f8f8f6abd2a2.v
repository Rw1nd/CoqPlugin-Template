(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_function_stacksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8f8f6abd2a2.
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


(* Extracted target lemma. *)
Lemma linz_transf_function_stacksize :
  forall f tf,
    transf_function f = OK tf ->
    Linear.fn_stacksize tf = LTL.fn_stacksize f.
Proof.
  intros f tf H.
  unfold transf_function in H.
  destruct (enumerate f) eqn:Henum; simpl in H; try discriminate.
  inversion H; subst.
  reflexivity.
Qed.

End CoqLoad_f8f8f6abd2a2.
