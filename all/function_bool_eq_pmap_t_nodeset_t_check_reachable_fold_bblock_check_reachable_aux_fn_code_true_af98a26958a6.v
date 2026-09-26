(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_check_reachable_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_af98a26958a6.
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
Lemma linz_check_reachable_eq :
  forall f reach s,
    check_reachable f reach s =
    PTree.fold (check_reachable_aux reach s) (LTL.fn_code f) true.
Proof.
  reflexivity.
Qed.

End CoqLoad_af98a26958a6.
