(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_from_list_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2ae9e6f07e5b.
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

Fixpoint user_from_list_acc {T : Type} (acc : pmap T) (i : positive) (ls : list T) : pmap T :=
  match ls with
  | nil => acc
  | x :: xs => user_from_list_acc (pmap_insert i x acc) (Pos.succ i) xs
  end.


(* Extracted target lemma. *)
Lemma user_from_list_nil :
  forall (T : Type),
    @from_list T nil = @pmap_empty T.
Proof.
  intros T.
  unfold from_list.
  reflexivity.
Qed.

End CoqLoad_2ae9e6f07e5b.
