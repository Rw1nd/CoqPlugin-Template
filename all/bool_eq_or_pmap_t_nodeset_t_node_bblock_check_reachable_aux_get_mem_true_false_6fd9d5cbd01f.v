(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_check_reachable_aux_mem_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fd9d5cbd01f.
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
Lemma linz_check_reachable_aux_mem_inv :
  forall reach s pc bb,
    check_reachable_aux reach s true pc bb = true ->
    reach !! pc = false \/ Nodeset.mem pc s = true.
Proof.
  intros reach s pc bb H.
  unfold check_reachable_aux in H.
  destruct (reach !! pc) eqn:Hreach.
  - simpl in H.
    destruct (Nodeset.mem pc s) eqn:Hmem; try discriminate.
    right.
    reflexivity.
  - left.
    reflexivity.
Qed.

End CoqLoad_6fd9d5cbd01f.
