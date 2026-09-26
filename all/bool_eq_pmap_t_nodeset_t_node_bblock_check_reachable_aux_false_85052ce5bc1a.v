(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_check_reachable_aux_ok_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85052ce5bc1a.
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
Lemma linz_check_reachable_aux_ok_false :
  forall reach s pc bb,
    check_reachable_aux reach s false pc bb = false.
Proof.
  intros reach s pc bb.
  unfold check_reachable_aux.
  destruct (reach !! pc); reflexivity.
Qed.

End CoqLoad_85052ce5bc1a.
