(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_80_theories_Structures_MonadLaws.v
   Target lemma: monad_t_lift_bind_return_explicit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6003502a6e5.
Require Import Setoid.

Require Import Coq.Classes.Morphisms.

Require Import Coq.Logic.FunctionalExtensionality.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Data.Fun.

Require Import ExtLib.Data.Unit.

Class MonadZeroLaws {m : Type -> Type} `{Monad m} (MZ : MonadZero m) := {
  bind_zero :
    forall {A} {B} (f : A -> m B),
      bind mzero f = mzero
}.

Class MonadReaderLaws {S : Type} {m : Type -> Type} `{Monad m}
      (MR : MonadReader S m) := {
  ask_local :
    forall f : S -> S,
      local f ask =
      bind ask (fun x => ret (f x));
  local_bind :
    forall {A} {B} (aM : m A) (f : S -> S) (g : A -> m B),
      local f (bind aM g) =
      bind (local f aM) (fun x => local f (g x));
  local_ret :
    forall {A} (x : A) (f : S -> S),
      local f (ret x) = ret x;
  local_local :
    forall {T} (s s' : S -> S) (c : m T),
      local s (local s' c) =
      local (fun x => s' (s x)) c
}.

Class MonadFixLaws {m : Type -> Type} (MF : MonadFix m) : Type := {
  mleq :
    forall {T}, relation T -> relation (m T);
  mfix_monotonic :
    forall {T} {U} (F : (T -> m U) -> T -> m U),
      respectful eq (mleq eq) (mfix F) (F (mfix F))
}.

Class MonadLaws {m : Type -> Type} `{Monad m} := {
  bind_of_return :
    forall {A} {B} (a : A) (f : A -> m B),
      bind (ret a) f = f a;
  return_of_bind :
    forall {A} (aM : m A),
      bind aM ret = aM;
  bind_associativity :
    forall {A} {B} {C} (aM : m A) (f : A -> m B) (g : B -> m C),
      bind (bind aM f) g = bind aM (fun a => bind (f a) g)
}.

Class MonadStateLaws {S : Type} {m : Type -> Type} `{Monad m}
      (MS : MonadState S m) := {
  get_put :
    bind get put = ret tt;
  put_get :
    forall x : S,
      bind (put x) (fun _ => get) =
      bind (put x) (fun _ => ret x);
  put_put :
    forall {A} (x y : S) (f : unit -> m A),
      bind (put x) (fun _ => bind (put y) f) =
      bind (put y) f;
  get_get :
    forall {A} (f : S -> S -> m A),
      bind get (fun s => bind get (f s)) =
      bind get (fun s => f s s);
  get_ignore :
    forall {A} (aM : m A),
      bind get (fun _ => aM) = aM
}.

Class MonadTLaws {m n : Type -> Type} `{Monad m}
      (nM : Monad n) (MT : MonadT m n) := {
  lift_ret :
    forall {T} (x : T),
      lift (ret x) = ret x;
  lift_bind :
    forall {T} {U} (c : n T) (f : T -> n U),
      lift (bind c f) =
      bind (lift c) (fun x => lift (f x))
}.

Section MonadFacts.

Context {m : Type -> Type}.

Context {MM : Monad m}.

Context {ML : MonadLaws (m := m)}.

End MonadFacts.

Section MonadZeroFacts.

Context {m : Type -> Type}.

Context {MM : Monad m}.

Context {MZ : MonadZero m}.

Context {MZL : MonadZeroLaws (m := m) MZ}.

End MonadZeroFacts.

Section ReaderFacts.

Context {S : Type}.

Context {m : Type -> Type}.

Context {MM : Monad m}.

Context {MR : MonadReader S m}.

Context {ML : MonadLaws (m := m)}.

Context {MRL : MonadReaderLaws (S := S) (m := m) MR}.

End ReaderFacts.

Section StateFacts.

Context {S : Type}.

Context {m : Type -> Type}.

Context {MM : Monad m}.

Context {MS : MonadState S m}.

Context {ML : MonadLaws (m := m)}.

Context {MSL : MonadStateLaws (S := S) (m := m) MS}.

End StateFacts.

Section MonadFixFacts.

Context {m : Type -> Type}.

Context {MF : MonadFix m}.

Context {MFL : MonadFixLaws (m := m) MF}.

End MonadFixFacts.

Section MonadTFacts.

Context {m n : Type -> Type}.

Context {MM : Monad m}.

Context {NM : Monad n}.

Context {MT : MonadT m n}.

Context {ML : MonadLaws (m := m)}.

Context {MTL : MonadTLaws (m := m) (n := n) NM MT}.


(* Extracted target lemma. *)
Lemma monad_t_lift_bind_return_explicit :
    forall {T} (c : n T),
      lift (bind c ret) = bind (lift c) (fun x => ret x).
  Proof.
    intros.
    rewrite lift_bind.
    assert
      (Hfun : (fun x : T => lift (ret x)) = (fun x : T => ret x)).
    {
      apply functional_extensionality.
      intro x.
      exact (lift_ret x).
    }
    rewrite Hfun.
    reflexivity.
  Qed.

End MonadTFacts.
End CoqLoad_e6003502a6e5.
