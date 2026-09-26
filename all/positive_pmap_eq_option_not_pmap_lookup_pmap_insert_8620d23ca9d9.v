(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_lookup_insert_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8620d23ca9d9.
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
Lemma user_pmap_lookup_insert_neq :
  forall (T : Type) (p q : positive) (v : T) (m : pmap T),
    p <> q ->
    pmap_lookup q (pmap_insert p v m) = pmap_lookup q m.
Proof.
  intros T p q v m Hneq.
  (* Reuse ExtLib's lookup/insert inequality lemma (coq9-compatible). *)
  exact (@pmap_lookup_insert_neq T m p v q Hneq v).
Qed.

End CoqLoad_8620d23ca9d9.
