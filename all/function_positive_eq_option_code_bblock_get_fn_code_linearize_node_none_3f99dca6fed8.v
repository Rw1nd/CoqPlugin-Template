(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_node_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f99dca6fed8.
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
Lemma linz_linearize_node_none :
  forall f pc k,
    (LTL.fn_code f) ! pc = None ->
    linearize_node f pc k = k.
Proof.
  intros f pc k H.
  unfold linearize_node.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_3f99dca6fed8.
