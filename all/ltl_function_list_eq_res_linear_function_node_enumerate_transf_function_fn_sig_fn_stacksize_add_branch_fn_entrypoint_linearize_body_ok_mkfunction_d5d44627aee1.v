(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_function_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d5d44627aee1.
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
Lemma linz_transf_function_ok :
  forall f enum,
    enumerate f = OK enum ->
    transf_function f =
    OK (Linear.mkfunction (LTL.fn_sig f) (LTL.fn_stacksize f)
         (add_branch (LTL.fn_entrypoint f) (linearize_body f enum))).
Proof.
  intros f enum H.
  unfold transf_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d5d44627aee1.
