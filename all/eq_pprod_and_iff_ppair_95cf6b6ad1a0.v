(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_95cf6b6ad1a0.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.

Lemma ppair_inj_fst
  : forall (T U : Type) (x1 x2 : T) (y1 y2 : U),
    ppair x1 y1 = ppair x2 y2 ->
    x1 = x2.
Proof.
  intros T U x1 x2 y1 y2 H.
  now inversion H.
Qed.

Lemma ppair_inj_snd
  : forall (T U : Type) (x1 x2 : T) (y1 y2 : U),
    ppair x1 y1 = ppair x2 y2 ->
    y1 = y2.
Proof.
  intros T U x1 x2 y1 y2 H.
  now inversion H.
Qed.


(* Extracted target lemma. *)
Lemma ppair_eq_iff
  : forall (T U : Type) (x1 x2 : T) (y1 y2 : U),
    ppair x1 y1 = ppair x2 y2 <-> x1 = x2 /\ y1 = y2.
Proof.
  intros T U x1 x2 y1 y2.
  split.
  - intro H.
    split.
    + exact (ppair_inj_fst H).
    + exact (ppair_inj_snd H).
  - intros [Hx Hy].
    subst.
    reflexivity.
Qed.

End CoqLoad_95cf6b6ad1a0.
