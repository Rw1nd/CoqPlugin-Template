(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_of_list_cons_dup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e5292c3c669b.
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
Lemma linz_nodeset_of_list_cons_dup :
  forall hd tl s,
    Nodeset.mem hd s = true ->
    nodeset_of_list (hd :: tl) s =
    Error (msg ("Linearize: duplicates in enumeration"%string)).
Proof.
  intros hd tl s H.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_e5292c3c669b.
