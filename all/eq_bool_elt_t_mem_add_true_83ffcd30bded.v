(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_mem_add
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_83ffcd30bded.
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
Lemma linz_nodeset_mem_add :
  forall x y s,
    Nodeset.mem y s = true ->
    Nodeset.mem y (Nodeset.add x s) = true.
Proof.
  intros x y s H.
  apply Nodeset.mem_1.
  apply Nodeset.add_2.
  apply Nodeset.mem_2.
  exact H.
Qed.

End CoqLoad_83ffcd30bded.
