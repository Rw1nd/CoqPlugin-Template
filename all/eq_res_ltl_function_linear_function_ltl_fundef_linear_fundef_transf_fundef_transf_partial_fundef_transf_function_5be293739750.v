(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_transf_fundef_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5be293739750.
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
Lemma linz_transf_fundef_eq :
  forall f,
    transf_fundef f = AST.transf_partial_fundef transf_function f.
Proof.
  reflexivity.
Qed.

End CoqLoad_5be293739750.
