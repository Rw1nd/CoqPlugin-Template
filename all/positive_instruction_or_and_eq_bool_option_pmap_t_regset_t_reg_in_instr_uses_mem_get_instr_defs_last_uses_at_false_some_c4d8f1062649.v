(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4d8f1062649.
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

Lemma derived_last_uses_at_def_dead:
  forall live pc i r,
    instr_defs i = Some r ->
    Regset.mem r (live !! pc) = false ->
    last_uses_at live pc i =
      r :: List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i).
Proof.
  intros live pc i r Hdef Hmem.
  unfold last_uses_at.
  rewrite Hdef.
  rewrite Hmem.
  reflexivity.
Qed.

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

Lemma derived_last_uses_at_def_in:
  forall live pc i r,
    instr_defs i = Some r ->
    Regset.mem r (live !! pc) = false ->
    List.In r (last_uses_at live pc i).
Proof.
  intros live pc i r Hdef Hmem.
  rewrite (derived_last_uses_at_def_dead live pc i r Hdef Hmem).
  simpl.
  auto.
Qed.


(* Extracted target lemma. *)
Lemma derived_last_uses_at_complete:
  forall live pc i r,
    (List.In r (instr_uses i) /\ Regset.mem r (live !! pc) = false)
    \/ (instr_defs i = Some r /\ Regset.mem r (live !! pc) = false) ->
    List.In r (last_uses_at live pc i).
Proof.
  intros live pc i r H.
  destruct H as [[Huse Hmem] | [Hdef Hmem]].
  - apply derived_last_uses_at_use_in; assumption.
  - apply derived_last_uses_at_def_in; assumption.
Qed.

End CoqLoad_c4d8f1062649.
