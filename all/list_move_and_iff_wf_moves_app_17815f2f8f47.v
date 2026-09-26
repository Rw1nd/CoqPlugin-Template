(* Source: extracted_lemmas-gpt/compcert/compcert_30_backend_Allocproof.v
   Target lemma: wf_moves_app_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_17815f2f8f47.
From Coq Require Import FunInd FSets.

From compcert Require Import Coqlib Ordered Maps Errors Integers Floats.

From compcert Require Import AST Linking Lattice Kildall.

From compcert Require Import Values Memory Globalenvs Events Smallstep.

From compcert Require Archi.

From compcert Require Import Op Registers RTL Locations Conventions RTLtyping LTL.

From compcert Require Import Allocation.

Definition wf_move (m : move) : Prop :=
  match m with
  | MV (S _ _ _) (S _ _ _) => False
  | _ => True
  end.

Definition wf_moves (mv : moves) : Prop := List.Forall wf_move mv.

Definition expand_move (m : move) : LTL.instruction :=
  match m with
  | MV (R src) (R dst) => LTL.Lop Omove (src :: nil) dst
  | MV (S sl ofs ty) (R dst) => LTL.Lgetstack sl ofs ty dst
  | MV (R src) (S sl ofs ty) => LTL.Lsetstack src sl ofs ty
  | MV (S _ _ _) (S _ _ _) => LTL.Lreturn
  | MVmakelong src1 src2 dst => LTL.Lop Omakelong (src1 :: src2 :: nil) dst
  | MVlowlong src dst => LTL.Lop Olowlong (src :: nil) dst
  | MVhighlong src dst => LTL.Lop Ohighlong (src :: nil) dst
  end.

Definition expand_moves (mv : moves) (k : LTL.bblock) : LTL.bblock :=
  List.app (List.map expand_move mv) k.

Lemma wf_moves_app :
  forall mv1 mv2,
    wf_moves mv1 ->
    wf_moves mv2 ->
    wf_moves (List.app mv1 mv2).
Proof.
  induction mv1 as [|m mv1 IH]; simpl; intros mv2 H1 H2.
  - exact H2.
  - inversion H1; subst.
    constructor.
    + auto.
    + apply IH; auto.
Qed.

Lemma wf_moves_app_inv_left :
  forall mv1 mv2,
    wf_moves (List.app mv1 mv2) ->
    wf_moves mv1.
Proof.
  induction mv1 as [|m mv1 IH]; simpl; intros mv2 H.
  - constructor.
  - inversion H; subst.
    constructor.
    + auto.
    + apply (IH mv2); assumption.
Qed.

Lemma wf_moves_app_inv_right :
  forall mv1 mv2,
    wf_moves (List.app mv1 mv2) ->
    wf_moves mv2.
Proof.
  induction mv1 as [|m mv1 IH]; simpl; intros mv2 H.
  - exact H.
  - inversion H; subst. apply IH. assumption.
Qed.


(* Extracted target lemma. *)
Lemma wf_moves_app_iff :
  forall mv1 mv2,
    wf_moves (List.app mv1 mv2) <-> wf_moves mv1 /\ wf_moves mv2.
Proof.
  intros. split; intro H.
  - split.
    + apply wf_moves_app_inv_left with (mv2 := mv2). exact H.
    + apply wf_moves_app_inv_right with (mv1 := mv1). exact H.
  - destruct H as [H1 H2]. apply wf_moves_app; assumption.
Qed.

End CoqLoad_17815f2f8f47.
