(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_here_union
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_003c74e5f595.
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

Definition user_pmap_equiv {T : Type} (m1 m2 : pmap T) : Prop :=
  forall p : positive, pmap_lookup p m1 = pmap_lookup p m2.


(* Extracted target lemma. *)
Lemma user_pmap_here_union :
  forall (T : Type) (m1 m2 : pmap T),
    pmap_here (pmap_union m1 m2) =
    match pmap_here m1 with
    | Some x => Some x
    | None => pmap_here m2
    end.
Proof.
  intros T m1 m2.
  destruct m1; destruct m2; reflexivity.
Qed.

End CoqLoad_003c74e5f595.
