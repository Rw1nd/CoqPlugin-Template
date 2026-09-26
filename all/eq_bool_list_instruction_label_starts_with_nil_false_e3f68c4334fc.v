(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_starts_with_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e3f68c4334fc.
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
Lemma linz_starts_with_nil :
  forall lbl,
    starts_with lbl nil = false.
Proof.
  reflexivity.
Qed.

End CoqLoad_e3f68c4334fc.
