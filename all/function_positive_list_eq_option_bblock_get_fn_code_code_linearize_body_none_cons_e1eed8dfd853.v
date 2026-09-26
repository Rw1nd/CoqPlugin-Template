(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_body_cons_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1eed8dfd853.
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
Lemma linz_linearize_body_cons_none :
  forall f pc enum,
    (LTL.fn_code f) ! pc = None ->
    linearize_body f (pc :: enum) = linearize_body f enum.
Proof.
  intros f pc enum H.
  unfold linearize_body.
  rewrite list_fold_right_eq.
  unfold linearize_node.
  destruct ((LTL.fn_code f) ! pc) as [b'|] eqn:Heq.
  - discriminate H.
  - reflexivity.
Qed.

End CoqLoad_e1eed8dfd853.
