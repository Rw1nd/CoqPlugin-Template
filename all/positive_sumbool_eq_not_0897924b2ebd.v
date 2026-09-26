(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_positive_eq_dec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0897924b2ebd.
Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Data.Option.

Require Import ExtLib.Data.Positive.

Require Import ExtLib.Tactics.Cases.

Require Import ExtLib.Data.Map.FMapPositive.

Require Import Coq.PArith.PArith.

Require Import Coq.Lists.List.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma user_positive_eq_dec :
  forall p q : positive, {p = q} + {p <> q}.
Proof.
  decide equality.
Defined.

End CoqLoad_0897924b2ebd.
