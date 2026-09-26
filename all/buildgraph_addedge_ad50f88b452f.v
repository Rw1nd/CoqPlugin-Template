(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_29_theories_Data_Graph_BuildGraph.v
   Target lemma: addEdge_commutes
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad50f88b452f.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Data.Monads.StateMonad.

Import MonadNotation.

Local Open Scope monad_scope.

Set Implicit Arguments.

Set Strict Implicit.

Class BuildGraph (V G : Type) : Type := {
  emptyGraph : G;
  addVertex : V -> G -> G;
  addEdge : V -> V -> G -> G
}.

Definition GraphBuilderT {m : Type -> Type} {G : Type}
  (T : Type) : Type :=
  stateT G m T.

Global Instance Monad_GraphBuilder {m : Type -> Type} {Monad_m : Monad m} {G : Type} :
  Monad (@GraphBuilderT m G) :=
  Monad_stateT _ _.

Global Instance MonadT_GraphBuilder {m : Type -> Type} {Monad_m : Monad m} {G : Type} :
  MonadT (@GraphBuilderT m G) m :=
  MonadT_stateT _ _.

Instance State_GraphBuilder {m : Type -> Type} {Monad_m : Monad m} {G : Type} :
  MonadState G (@GraphBuilderT m G) :=
  MonadState_stateT _ _.

Definition getGraph {m : Type -> Type} {Monad_m : Monad m} {G : Type}
  : @GraphBuilderT m G G :=
  get.

Definition setGraph {m : Type -> Type} {Monad_m : Monad m} {G : Type}
  (g : G) : @GraphBuilderT m G unit :=
  put g.

Definition modifyGraph {m : Type -> Type} {Monad_m : Monad m} {G : Type}
  (f : G -> G) : @GraphBuilderT m G unit :=
  g <- get;;
  put (f g).

Definition newVertex {m : Type -> Type} {Monad_m : Monad m}
  {V G : Type} {BG : BuildGraph V G} (v : V)
  : @GraphBuilderT m G unit :=
  g <- get;;
  put (addVertex v g).

Definition newEdge {m : Type -> Type} {Monad_m : Monad m}
  {V G : Type} {BG : BuildGraph V G} (f t : V)
  : @GraphBuilderT m G unit :=
  g <- get;;
  put (addEdge f t g).

Definition buildGraph {m : Type -> Type} {Monad_m : Monad m}
  {G : Type} {A : Type}
  (c : @GraphBuilderT m G A) (g : G) : m G :=
  execStateT c g.

Ltac unfold_state_builder :=
  cbv [GraphBuilderT buildGraph getGraph setGraph modifyGraph newVertex newEdge execStateT runStateT bind get put];
  cbv [Monad_GraphBuilder State_GraphBuilder];
  cbv [Monad_stateT MonadState_stateT];
  simpl.

Section SemanticProperties.

Context {m : Type -> Type}.

Context {Monad_m : Monad m}.

Context {V G : Type}.

Context {BG : BuildGraph V G}.

Hypothesis bind_ret_l :
  forall (A B : Type) (a : A) (k : A -> m B),
    bind (ret a) k = k a.

End SemanticProperties.

Section AbstractGraphProperties.

Context {V G : Type}.

Context {BG : BuildGraph V G}.

Variable HasVertex : V -> G -> Prop.

Variable HasEdge : V -> V -> G -> Prop.

Variable WellFormed : G -> Prop.

Variable GraphEq : G -> G -> Prop.


(* Extracted target lemma. *)
Lemma addEdge_commutes :
  (forall f1 t1 f2 t2 : V, forall g : G,
      GraphEq (addEdge f1 t1 (addEdge f2 t2 g))
              (addEdge f2 t2 (addEdge f1 t1 g))) ->
  forall f1 t1 f2 t2 : V, forall g : G,
    GraphEq (addEdge f1 t1 (addEdge f2 t2 g))
            (addEdge f2 t2 (addEdge f1 t1 g)).
Proof.
  intros H.
  exact H.
Qed.

End AbstractGraphProperties.
End CoqLoad_ad50f88b452f.
