(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_filtered_instr_uses_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85b05c58c104.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.


(* Extracted target lemma. *)
Lemma derived_filtered_instr_uses_intro:
  forall live pc i r,
    List.In r (instr_uses i) ->
    Regset.mem r (live !! pc) = false ->
    List.In r
      (List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i)).
Proof.
  intros live pc i r Huse Hmem.
  apply filter_In.
  split.
  - exact Huse.
  - rewrite Hmem. reflexivity.
Qed.

End CoqLoad_85b05c58c104.
