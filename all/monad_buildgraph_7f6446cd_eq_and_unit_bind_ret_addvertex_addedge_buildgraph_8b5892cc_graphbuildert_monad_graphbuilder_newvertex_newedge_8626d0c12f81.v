(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_29_theories_Data_Graph_BuildGraph.v
   Target lemma: buildGraph_newVertex_then_newEdge_result_and_well_formedness
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8626d0c12f81.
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

End AbstractGraphProperties.

Section BuilderObservationalProperties.

Context {m : Type -> Type}.

Context {Monad_m : Monad m}.

Context {V G : Type}.

Context {BG : BuildGraph V G}.

Hypothesis bind_ret_l :
  forall (A B : Type) (a : A) (k : A -> m B),
    bind (ret a) k = k a.

Variable HasVertex : V -> G -> Prop.

Variable HasEdge : V -> V -> G -> Prop.

Variable WellFormed : G -> Prop.

Hypothesis vertex_after_addVertex :
  forall v : V, forall g : G, HasVertex v (addVertex v g).

Hypothesis edge_after_addEdge :
  forall f t : V, forall g : G, HasEdge f t (addEdge f t g).

Hypothesis wf_after_addVertex :
  forall v : V, forall g : G, WellFormed g -> WellFormed (addVertex v g).

Hypothesis wf_after_addEdge :
  forall f t : V, forall g : G, WellFormed g -> WellFormed (addEdge f t g).


(* Extracted target lemma. *)
Lemma buildGraph_newVertex_then_newEdge_result_and_well_formedness :
  forall (v f t : V) (g : G),
    WellFormed g ->
    buildGraph (@newVertex m Monad_m V G BG v ;; @newEdge m Monad_m V G BG f t) g =
    ret (addEdge f t (addVertex v g)) /\
    WellFormed (addEdge f t (addVertex v g)).
Proof.
  intros.
  split.
  - unfold_state_builder.
    repeat rewrite bind_ret_l.
    reflexivity.
  - apply wf_after_addEdge.
    apply wf_after_addVertex.
    assumption.
Qed.

End BuilderObservationalProperties.
End CoqLoad_8626d0c12f81.
