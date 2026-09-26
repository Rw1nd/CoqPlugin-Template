(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_node_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f2b1e65b5a7.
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
Lemma linz_linearize_node_some :
  forall f pc b k,
    (LTL.fn_code f) ! pc = Some b ->
    linearize_node f pc k = Linear.Llabel pc :: linearize_block b k.
Proof.
  intros f pc b k H.
  unfold linearize_node.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_1f2b1e65b5a7.
