(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: dfs'_seen_branch_In
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c6dad7ea42c.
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

Lemma list_in_dec_true_iff :
  forall v ls, list_in_dec v ls = true <-> In v ls.
Proof.
  intros v ls.
  induction ls as [| x xs IH].
  - simpl. split; intro H.
    + discriminate H.
    + contradiction.
  - simpl.
    destruct (eq_dec x v) as [Heq | Hneq].
    + split; intro H.
      * left. rewrite Heq. reflexivity.
      * reflexivity.
    + rewrite IH.
      split; intro H.
      * right. exact H.
      * destruct H as [H | H].
        { exfalso. apply Hneq. exact H. }
        { exact H. }
Qed.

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

Section MonadFacts.

Context {m : Type -> Type}.

Context {M : Monad m}.

Variable dfs' : V -> list V -> m (list V).

Hypothesis dfs'_unfold :
  forall from seen,
    dfs' from seen =
      if list_in_dec from seen
      then ret (m:=m) seen
      else
        foldM
          (fun v acc =>
             if list_in_dec v acc
             then ret (m:=m) acc
             else dfs' v acc)
          (ret (m:=m) seen)
          (successors g from).

Definition dfs_fold_step (v : V) (acc : list V) : m (list V) :=
  if list_in_dec v acc
  then ret (m:=m) acc
  else dfs' v acc.

Lemma dfs'_seen_branch :
  forall from seen,
    list_in_dec from seen = true ->
    dfs' from seen = ret (m:=m) seen.
Proof.
  intros from seen H.
  rewrite dfs'_unfold.
  rewrite H.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma dfs'_seen_branch_In :
  forall from seen,
    In from seen ->
    dfs' from seen = ret (m:=m) seen.
Proof.
  intros from seen Hin.
  apply dfs'_seen_branch.
  apply (proj2 (list_in_dec_true_iff from seen)).
  exact Hin.
Qed.

End MonadFacts.
End GraphFacts.
End DFS_Facts.
End CoqLoad_3c6dad7ea42c.
