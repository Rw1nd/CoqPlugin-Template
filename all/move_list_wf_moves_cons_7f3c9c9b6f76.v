(* Source: extracted_lemmas-gpt/compcert/compcert_30_backend_Allocproof.v
   Target lemma: wf_moves_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7f3c9c9b6f76.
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

Lemma wf_moves_cons_iff :
  forall m mv,
    wf_moves (m :: mv) <-> wf_move m /\ wf_moves mv.
Proof.
  intros. split; intro H.
  - inversion H; subst. auto.
  - destruct H as [A B]. constructor; auto.
Qed.


(* Extracted target lemma. *)
Lemma wf_moves_tail :
  forall m mv,
    wf_moves (m :: mv) ->
    wf_moves mv.
Proof.
  intros m mv H.
  destruct (proj1 (wf_moves_cons_iff m mv) H) as [_ Hmv].
  exact Hmv.
Qed.

End CoqLoad_7f3c9c9b6f76.
