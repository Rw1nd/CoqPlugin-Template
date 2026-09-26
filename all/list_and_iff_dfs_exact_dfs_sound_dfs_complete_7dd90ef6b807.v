(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: dfs_exact_iff_sound_complete
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7dd90ef6b807.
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

End MonadFacts.

Section TopLevelFacts.

Variable dfs : V -> list V.

Definition dfs_sound : Prop :=
  forall from v, In v (dfs from) -> graph_reachable from v.

Definition dfs_complete : Prop :=
  forall from v, graph_reachable from v -> In v (dfs from).

Definition dfs_exact : Prop :=
  forall from v, In v (dfs from) <-> graph_reachable from v.

Lemma dfs_exact_sound :
  dfs_exact -> dfs_sound.
Proof.
  unfold dfs_exact, dfs_sound.
  intros H from v Hin.
  apply (proj1 (H from v)).
  exact Hin.
Qed.

Lemma dfs_exact_complete :
  dfs_exact -> dfs_complete.
Proof.
  unfold dfs_exact, dfs_complete.
  intros H from v Hreach.
  apply (proj2 (H from v)).
  exact Hreach.
Qed.


(* Extracted target lemma. *)
Theorem dfs_exact_iff_sound_complete :
  dfs_exact <-> dfs_sound /\ dfs_complete.
Proof.
  split.
  - intro H.
    split.
    + apply dfs_exact_sound. exact H.
    + apply dfs_exact_complete. exact H.
  - intros [Hsound Hcomplete].
    unfold dfs_exact, dfs_sound, dfs_complete in *.
    intros from v.
    split.
    + apply Hsound.
    + apply Hcomplete.
Qed.

End TopLevelFacts.
End GraphFacts.
End DFS_Facts.
End CoqLoad_7dd90ef6b807.
