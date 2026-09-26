(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_reachable_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf8feadc0cbe.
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
Lemma linz_reachable_spec :
  forall f,
    (reachable_aux f = None /\ reachable f = PMap.init true) \/
    (exists rs, reachable_aux f = Some rs /\ reachable f = rs).
Proof.
  intros f.
  unfold reachable.
  destruct (reachable_aux f) as [rs |] eqn:Hreach.
  - right.
    exists rs.
    split; auto.
  - left.
    split; auto.
Qed.

End CoqLoad_bf8feadc0cbe.
