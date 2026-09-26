(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_last_uses_at_in_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3d002d56e4b.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.

Lemma derived_filtered_instr_uses_elim:
  forall live pc i r,
    List.In r
      (List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i)) ->
    List.In r (instr_uses i) /\ Regset.mem r (live !! pc) = false.
Proof.
  intros live pc i r H.
  apply filter_In in H.
  destruct H as [H1 H2].
  split.
  - exact H1.
  - destruct (Regset.mem r (live !! pc)) eqn:Hm; simpl in H2.
    + discriminate.
    + reflexivity.
Qed.

Lemma derived_last_uses_at_in_uses_or_def:
  forall live pc i r,
    List.In r (last_uses_at live pc i) ->
    (List.In r (instr_uses i) /\ Regset.mem r (live !! pc) = false)
    \/ (instr_defs i = Some r /\ Regset.mem r (live !! pc) = false).
Proof.
  intros live pc i r H.
  unfold last_uses_at in H.
  remember (List.filter (fun r0 => negb (Regset.mem r0 (live !! pc))) (instr_uses i)) as lu.
  destruct (instr_defs i) as [d|] eqn:Hdef.
  - destruct (Regset.mem d (live !! pc)) eqn:Hmd.
    + left.
      subst lu.
      eapply derived_filtered_instr_uses_elim; eauto.
    + simpl in H.
      destruct H as [Hr | H].
      * subst r.
        right.
        split; auto.
      * left.
        subst lu.
        eapply derived_filtered_instr_uses_elim; eauto.
  - left.
    subst lu.
    eapply derived_filtered_instr_uses_elim; eauto.
Qed.


(* Extracted target lemma. *)
Lemma derived_last_uses_at_in_dead:
  forall live pc i r,
    List.In r (last_uses_at live pc i) ->
    Regset.mem r (live !! pc) = false.
Proof.
  intros live pc i r H.
  destruct (derived_last_uses_at_in_uses_or_def live pc i r H) as [[_ Hm] | [_ Hm]].
  - exact Hm.
  - exact Hm.
Qed.

End CoqLoad_d3d002d56e4b.
