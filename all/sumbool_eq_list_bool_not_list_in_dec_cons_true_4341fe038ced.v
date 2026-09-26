(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: list_in_dec_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4341fe038ced.
Require Import Coq.Lists.List.

Require Import Coq.PArith.BinPos.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Data.Graph.Graph.

Require Import ExtLib.Data.Monads.FuelMonad.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import ExtLib.Data.List.

Require Import ExtLib.Core.RelDec.

Require Import Coq.NArith.BinNat.

Section DFS_Facts.

Context {V : Type}.

Variable eq_dec : forall x y : V, {x = y} + {x <> y}.

Fixpoint list_in_dec (v : V) (ls : list V) : bool :=
  match ls with
  | nil => false
  | l :: ls => if eq_dec l v then true else list_in_dec v ls
  end.


(* Extracted target lemma. *)
Lemma list_in_dec_cons :
  forall v x xs,
    list_in_dec v (x :: xs) =
    if eq_dec x v then true else list_in_dec v xs.
Proof.
  reflexivity.
Qed.

End DFS_Facts.
End CoqLoad_4341fe038ced.
