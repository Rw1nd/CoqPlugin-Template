(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_function_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9beecc6ce8d0.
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
Lemma linz_transf_function_error :
  forall f msg0,
    enumerate f = Error msg0 ->
    transf_function f = Error msg0.
Proof.
  intros f msg0 H.
  unfold transf_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_9beecc6ce8d0.
