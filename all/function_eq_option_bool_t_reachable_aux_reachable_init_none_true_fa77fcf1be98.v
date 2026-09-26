(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_reachable_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa77fcf1be98.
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
Lemma linz_reachable_none :
  forall f,
    reachable_aux f = None ->
    reachable f = PMap.init true.
Proof.
  intros f H.
  unfold reachable.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_fa77fcf1be98.
