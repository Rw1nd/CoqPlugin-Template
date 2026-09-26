(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_use_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_64d166e4a6ff.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.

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


(* Extracted target lemma. *)
Lemma derived_last_uses_at_use_in:
  forall live pc i r,
    List.In r (instr_uses i) ->
    Regset.mem r (live !! pc) = false ->
    List.In r (last_uses_at live pc i).
Proof.
  intros live pc i r Huse Hmem.
  unfold last_uses_at.
  set (lu := List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i)).
  assert (Hlu: List.In r lu).
  {
    subst lu.
    apply derived_filtered_instr_uses_intro; assumption.
  }
  destruct (instr_defs i) as [d|] eqn:Hdef; simpl.
  - destruct (Regset.mem d (live !! pc)); simpl.
    + exact Hlu.
    + right; exact Hlu.
  - exact Hlu.
Qed.

End CoqLoad_64d166e4a6ff.
