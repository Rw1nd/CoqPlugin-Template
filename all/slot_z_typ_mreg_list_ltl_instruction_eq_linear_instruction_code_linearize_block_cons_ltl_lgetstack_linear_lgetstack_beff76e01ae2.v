(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_block_lgetstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_beff76e01ae2.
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
Lemma linz_linearize_block_lgetstack :
  forall sl ofs ty dst b k,
    linearize_block (LTL.Lgetstack sl ofs ty dst :: b) k =
    Linear.Lgetstack sl ofs ty dst :: linearize_block b k.
Proof.
  reflexivity.
Qed.

End CoqLoad_beff76e01ae2.
