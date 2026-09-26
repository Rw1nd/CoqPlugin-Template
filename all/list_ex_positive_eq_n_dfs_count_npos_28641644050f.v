(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: dfs_count_is_Npos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28641644050f.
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

Section GraphFacts.

Context {G : Type}.

Variable g : G.

Variable verticies : G -> list V.

Variable successors : G -> V -> list V.

Definition dfs_count : N :=
  Npos (List.fold_left (fun acc _ => Pos.succ acc) (verticies g) 1%positive).


(* Extracted target lemma. *)
Lemma dfs_count_is_Npos :
  exists p : positive, dfs_count = Npos p.
Proof.
  unfold dfs_count.
  eexists.
  reflexivity.
Qed.

End GraphFacts.
End DFS_Facts.
End CoqLoad_28641644050f.
