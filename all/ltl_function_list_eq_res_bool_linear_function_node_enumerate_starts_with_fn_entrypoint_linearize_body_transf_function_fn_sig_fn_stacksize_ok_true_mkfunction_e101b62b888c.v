(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_function_no_initial_goto
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e101b62b888c.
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
Lemma linz_transf_function_no_initial_goto :
  forall f enum,
    enumerate f = OK enum ->
    starts_with (LTL.fn_entrypoint f) (linearize_body f enum) = true ->
    transf_function f =
    OK (Linear.mkfunction (LTL.fn_sig f) (LTL.fn_stacksize f)
         (linearize_body f enum)).
Proof.
  intros f enum Hen Hstart.
  unfold transf_function.
  rewrite Hen.
  simpl.
  unfold add_branch.
  rewrite Hstart.
  reflexivity.
Qed.

End CoqLoad_e101b62b888c.
