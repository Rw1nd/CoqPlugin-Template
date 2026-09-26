(* Source: extracted_lemmas-gpt/compcert/compcert_43_backend_Allocation.v
   Target lemma: alloc_track_moves_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_121627f02c75.
From Coq Require Import FSets.

From compcert Require Import FSetAVLplus.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Lattice Kildall Memdata.

From compcert Require Import Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.


(* Extracted target lemma. *)
Lemma alloc_track_moves_app :
  forall env mv1 mv2 e,
    track_moves env (mv1 ++ mv2) e =
    match track_moves env mv2 e with
    | Some e' => track_moves env mv1 e'
    | None => None
    end.
Proof.
  intros env mv1.
  induction mv1 as [|m mv1 IH]; intros mv2 e.
  - simpl.
    destruct (track_moves env mv2 e) as [e'|] eqn:H.
    + reflexivity.
    + reflexivity.
  - destruct m; simpl; rewrite IH;
      destruct (track_moves env mv2 e); reflexivity.
Qed.

End CoqLoad_121627f02c75.
