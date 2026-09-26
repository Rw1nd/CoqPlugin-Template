(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_mem_add_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7310a088870e.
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
Lemma linz_nodeset_mem_add_inv :
  forall x y s,
    Nodeset.mem y (Nodeset.add x s) = true ->
    y = x \/ Nodeset.mem y s = true.
Proof.
  intros x y s H.
  destruct (peq y x) as [Heq | Hneq].
  - left; exact Heq.
  - right.
    apply Nodeset.mem_1.
    eapply Nodeset.add_3.
    + intro Heq.
      apply Hneq.
      symmetry.
      exact Heq.
    + apply Nodeset.mem_2.
      exact H.
Qed.

End CoqLoad_7310a088870e.
