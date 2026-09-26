(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_mem_add_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_663a0d2dfa8b.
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
Lemma linz_nodeset_mem_add_eq :
  forall x s,
    Nodeset.mem x (Nodeset.add x s) = true.
Proof.
  intros x s.
  apply Nodeset.mem_1.
  apply Nodeset.add_1.
  reflexivity.
Qed.

End CoqLoad_663a0d2dfa8b.
