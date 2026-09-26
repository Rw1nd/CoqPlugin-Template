(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: list_in_dec_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f94e6bd61286.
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
Lemma list_in_dec_nil :
  forall v, list_in_dec v nil = false.
Proof.
  reflexivity.
Qed.

End DFS_Facts.
End CoqLoad_f94e6bd61286.
