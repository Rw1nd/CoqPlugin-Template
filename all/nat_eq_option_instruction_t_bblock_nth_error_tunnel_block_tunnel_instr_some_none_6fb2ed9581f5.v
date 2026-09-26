(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_block_nth_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6fb2ed9581f5.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_block_nth_error :
  forall u b n,
    List.nth_error (tunnel_block u b) n =
    match List.nth_error b n with
    | Some i => Some (tunnel_instr u i)
    | None => None
    end.
Proof.
  intros u b.
  induction b as [|i tl IH]; intros [|n].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - simpl. exact (IH n).
Qed.

End CoqLoad_6fb2ed9581f5.
