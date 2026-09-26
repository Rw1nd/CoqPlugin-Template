(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_88_theories_Structures_MonadTrans.v
   Target lemma: composed_lift_is_monad_morphism
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c4620d1a374.
Require Import ExtLib.Structures.Monad.

Set Implicit Arguments.

Generalizable All Variables.

Class MonadT (m : Type -> Type) (mt : Type -> Type) : Type :=
{
  lift : forall {t}, mt t -> m t
}.

Class LawfulMonad (m : Type -> Type) `{Monad m} : Prop :=
{
  lawful_monad_left_identity :
    forall (A B : Type) (a : A) (f : A -> m B),
      @bind m _ A B (@ret m _ A a) f = f a;

  lawful_monad_right_identity :
    forall (A : Type) (x : m A),
      @bind m _ A A x (fun a => @ret m _ A a) = x;

  lawful_monad_associativity :
    forall (A B C : Type)
           (x : m A) (f : A -> m B) (g : B -> m C),
      @bind m _ B C (@bind m _ A B x f) g =
      @bind m _ A C x (fun a => @bind m _ B C (f a) g)
}.

Class LawfulMonadT (m mt : Type -> Type)
      `{Monad m} `{Monad mt} `{MonadT m mt} : Prop :=
{
  lawful_lift_ret :
    forall (A : Type) (a : A),
      lift (@ret mt _ A a) = @ret m _ A a;

  lawful_lift_bind :
    forall (A B : Type) (x : mt A) (f : A -> mt B),
      lift (@bind mt _ A B x f) =
      @bind m _ A B (lift x) (fun a => lift (f a))
}.

Definition monad_map
  {m : Type -> Type} `{Monad m} {A B : Type}
  (f : A -> B) (x : m A) : m B :=
  @bind m _ A B x (fun a => @ret m _ B (f a)).

Instance MonadT_identity (m : Type -> Type) : MonadT m m :=
{
  lift := fun _ x => x
}.

Definition composed_lift
  {m0 m1 m2 : Type -> Type}
  (T01 : MonadT m1 m0) (T12 : MonadT m2 m1)
  {A : Type} (x : m0 A) : m2 A :=
  @lift m2 m1 T12 A (@lift m1 m0 T01 A x).

Class LiftPreservesRelation
      (m mt : Type -> Type) `{MonadT m mt}
      (Rmt : forall A : Type, mt A -> mt A -> Prop)
      (Rm : forall A : Type, m A -> m A -> Prop) : Prop :=
{
  lift_relation_preserving :
    forall (A : Type) (x y : mt A),
      Rmt A x y ->
      Rm A (lift x) (lift y)
}.

Class BindExtensional (m : Type -> Type) `{Monad m} : Prop :=
{
  bind_extensional :
    forall (A B : Type) (x : m A) (f g : A -> m B),
      (forall a : A, f a = g a) ->
      @bind m _ A B x f = @bind m _ A B x g
}.

Section BasicLiftLemmas.

Context {m mt : Type -> Type}.

Context `{MonadT m mt}.

End BasicLiftLemmas.

Section RelationLiftLemmas.

Context {m mt : Type -> Type}.

Context `{MonadT m mt}.

Context (Rmt : forall A : Type, mt A -> mt A -> Prop).

Context (Rm : forall A : Type, m A -> m A -> Prop).

Context `{LiftPreservesRelation m mt Rmt Rm}.

End RelationLiftLemmas.

Section MonadMapLemmas.

Context {m : Type -> Type}.

Context `{LawfulMonad m}.

End MonadMapLemmas.

Section LawfulLiftLemmas.

Context {m mt : Type -> Type}.

Context `{LawfulMonadT m mt}.

End LawfulLiftLemmas.

Section SourceLawfulLiftLemmas.

Context {m mt : Type -> Type}.

Context `{LawfulMonadT m mt}.

Context `{LawfulMonad m}.

Context `{LawfulMonad mt}.

End SourceLawfulLiftLemmas.

Section BindExtensionalityLemmas.

Context {m : Type -> Type}.

Context `{Monad m}.

Context `{BindExtensional m}.

End BindExtensionalityLemmas.

Section LiftBindExtensionalityLemmas.

Context {m mt : Type -> Type}.

Context `{LawfulMonadT m mt}.

Context `{BindExtensional m}.

End LiftBindExtensionalityLemmas.

Section ComposedLiftLemmas.

Context {m0 m1 m2 : Type -> Type}.

Context (T01 : MonadT m1 m0).

Context (T12 : MonadT m2 m1).

End ComposedLiftLemmas.

Section LawfulComposedLiftLemmas.

Context {m0 m1 m2 : Type -> Type}.

Context `{Monad m0}.

Context `{Monad m1}.

Context `{Monad m2}.

Context (T01 : MonadT m1 m0).

Context (T12 : MonadT m2 m1).

Context `{LawfulMonadT m1 m0}.

Context `{LawfulMonadT m2 m1}.

Theorem composed_lift_preserves_ret :
    forall (A : Type) (a : A),
      composed_lift T01 T12 (@ret m0 _ A a) = @ret m2 _ A a.
  Proof.
    Admitted.

Theorem composed_lift_preserves_bind :
    forall (A B : Type) (x : m0 A) (f : A -> m0 B),
      composed_lift T01 T12 (@bind m0 _ A B x f) =
      @bind m2 _ A B (composed_lift T01 T12 x)
                     (fun a => composed_lift T01 T12 (f a)).
  Proof.
  Admitted.


(* Extracted target lemma. *)
Theorem composed_lift_is_monad_morphism :
    (forall (A : Type) (a : A),
        composed_lift T01 T12 (@ret m0 _ A a) = @ret m2 _ A a)
    /\
    (forall (A B : Type) (x : m0 A) (f : A -> m0 B),
        composed_lift T01 T12 (@bind m0 _ A B x f) =
        @bind m2 _ A B (composed_lift T01 T12 x)
                       (fun a => composed_lift T01 T12 (f a))).
  Proof.
    split.
    - exact composed_lift_preserves_ret.
    - exact composed_lift_preserves_bind.
  Qed.

End LawfulComposedLiftLemmas.
End CoqLoad_3c4620d1a374.
