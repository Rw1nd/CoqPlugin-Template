(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_mem_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d289cbac0a0a.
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
Lemma linz_nodeset_mem_empty :
  forall x,
    Nodeset.mem x Nodeset.empty = false.
Proof.
  intros x.
  destruct (Nodeset.mem x Nodeset.empty) eqn:Hm.
  - exfalso.
    pose proof Nodeset.empty_1 as Hempty.
    specialize (Hempty x).
    apply Hempty.
    apply Nodeset.mem_2.
    exact Hm.
  - reflexivity.
Qed.

End CoqLoad_d289cbac0a0a.
