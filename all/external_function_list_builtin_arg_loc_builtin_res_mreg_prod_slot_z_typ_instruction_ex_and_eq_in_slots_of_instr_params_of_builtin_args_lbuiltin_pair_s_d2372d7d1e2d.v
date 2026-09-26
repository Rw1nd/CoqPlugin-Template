(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: slots_of_instr_builtin_arg_sound_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d2372d7d1e2d.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.

Lemma slots_of_locs_sound_user:
  forall l s,
    In s (slots_of_locs l) ->
    exists sl, exists ofs, exists ty,
      s = (sl, ofs, ty) /\ In (S sl ofs ty) l.
Proof.
  induction l as [| a l IH]; simpl; intros s H.
  - contradiction.
  - destruct a as [r | sl0 ofs0 ty0].
    + destruct (IH s H) as [sl [ofs [ty [Hs Hin]]]].
      exists sl, ofs, ty.
      split; auto.
    + simpl in H.
      destruct H as [H | H].
      * inversion H; subst.
        exists sl0, ofs0, ty0.
        split; auto.
      * destruct (IH s H) as [sl [ofs [ty [Hs Hin]]]].
        exists sl, ofs, ty.
        split; auto.
Qed.


(* Extracted target lemma. *)
Lemma slots_of_instr_builtin_arg_sound_user:
  forall ef args res s,
    In s (slots_of_instr (Lbuiltin ef args res)) ->
    exists sl, exists ofs, exists ty,
      s = (sl, ofs, ty) /\ In (S sl ofs ty) (params_of_builtin_args args).
Proof.
  intros ef args res s H.
  simpl in H.
  apply slots_of_locs_sound_user.
  exact H.
Qed.

End CoqLoad_d2372d7d1e2d.
