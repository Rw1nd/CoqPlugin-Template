(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: graph_reachable_closed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93016e37627d.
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

Inductive graph_reachable : V -> V -> Prop :=
| graph_reachable_refl : forall x, graph_reachable x x
| graph_reachable_step :
    forall x y z,
      In y (successors g x) ->
      graph_reachable y z ->
      graph_reachable x z.

Definition successors_closed : Prop :=
  forall x y,
    In x (verticies g) ->
    In y (successors g x) ->
    In y (verticies g).


(* Extracted target lemma. *)
Lemma graph_reachable_closed :
  successors_closed ->
  forall x y,
    In x (verticies g) ->
    graph_reachable x y ->
    In y (verticies g).
Proof.
  intros Hclosed x y Hx Hreach.
  revert Hx.
  induction Hreach; intros Hx.
  - exact Hx.
  - apply IHHreach.
    eapply Hclosed; eauto.
Qed.

End GraphFacts.
End DFS_Facts.
End CoqLoad_93016e37627d.
