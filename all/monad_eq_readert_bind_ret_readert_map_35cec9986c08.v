(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_51_theories_Data_Monads_ReaderMonad.v
   Target lemma: readerT_map_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35cec9986c08.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Require Import Coq.Logic.FunctionalExtensionality.

Set Implicit Arguments.

Definition ap_compose {A B C : Type} (f : B -> C) (g : A -> B) (x : A) : C :=
  f (g x).

Section ReaderTDef.

Context {S : Type}.

Context {m : Type -> Type}.

Record readerT (t : Type) : Type := mkReaderT { runReaderT : S -> m t }.

Lemma readerT_eq :
    forall t (r1 r2 : readerT t),
      (forall s : S, runReaderT r1 s = runReaderT r2 s) ->
      r1 = r2.
  Proof.
    intros t r1 r2 H.
    destruct r1 as [f].
    destruct r2 as [g].
    simpl in H.
    f_equal.
    apply functional_extensionality.
    intro s.
    apply H.
  Qed.

End ReaderTDef.

Arguments mkReaderT {S m t} _.

Arguments runReaderT {S m t} _ _.

Section ReaderDef.

Context {S : Type}.

Record reader (t : Type) : Type := mkReader { runReader : S -> t }.

End ReaderDef.

Arguments mkReader {S t} _.

Arguments runReader {S t} _ _.

Section ReaderOps.

Context {S : Type}.

Definition reader_ret {A : Type} (a : A) : reader A :=
    mkReader (fun (_ : S) => a).

Definition reader_bind {A B : Type} (r : reader A) (k : A -> reader B) : reader B :=
    mkReader (fun (s : S) => runReader (k (runReader r s)) s).

Definition reader_map {A B : Type} (f : A -> B) (r : reader A) : reader B :=
    mkReader (fun (s : S) => f (runReader r s)).

Definition reader_ap {A B : Type} (rf : reader (A -> B)) (ra : reader A) : reader B :=
    mkReader (fun (s : S) => runReader rf s (runReader ra s)).

Definition reader_ask : reader S :=
    mkReader (fun (s : S) => s).

Definition reader_asks {A : Type} (f : S -> A) : reader A :=
    mkReader f.

Definition reader_local {A : Type} (f : S -> S) (r : reader A) : reader A :=
    mkReader (fun (s : S) => runReader r (f s)).

End ReaderOps.

Section ReaderTOps.

Context {S : Type}.

Context {m : Type -> Type}.

Context `{Monad m}.

Definition readerT_ret {A : Type} (a : A) : @readerT S m A :=
    mkReaderT (fun (_ : S) => ret a).

Definition readerT_bind {A B : Type} (r : @readerT S m A) (k : A -> @readerT S m B) :
    @readerT S m B :=
    mkReaderT (fun (s : S) => bind (runReaderT r s) (fun a => runReaderT (k a) s)).

Definition readerT_map {A B : Type} (f : A -> B) (r : @readerT S m A) : @readerT S m B :=
    readerT_bind r (fun a => readerT_ret (f a)).

Definition readerT_ap {A B : Type} (rf : @readerT S m (A -> B)) (ra : @readerT S m A) :
    @readerT S m B :=
    mkReaderT
      (fun (s : S) =>
         bind (runReaderT rf s)
              (fun f =>
                 bind (runReaderT ra s)
                      (fun a => ret (f a)))).

Definition readerT_ask : @readerT S m S :=
    mkReaderT (fun (s : S) => ret s).

Definition readerT_asks {A : Type} (f : S -> A) : @readerT S m A :=
    mkReaderT (fun (s : S) => ret (f s)).

Definition readerT_local {A : Type} (f : S -> S) (r : @readerT S m A) : @readerT S m A :=
    mkReaderT (fun (s : S) => runReaderT r (f s)).

Definition readerT_lift {A : Type} (x : m A) : @readerT S m A :=
    mkReaderT (fun (_ : S) => x).

End ReaderTOps.

Section ReaderTLaws.

Context {S : Type}.

Context {m : Type -> Type}.

Context `{Monad m}.

Hypothesis bind_ret_l :
    forall A B (a : A) (k : A -> m B),
      bind (ret a) k = k a.

Hypothesis bind_ret_r :
    forall A (x : m A),
      bind x (fun a : A => ret a) = x.

Hypothesis bind_assoc :
    forall A B C (x : m A) (f : A -> m B) (g : B -> m C),
      bind (bind x f) g = bind x (fun a : A => bind (f a) g).


(* Extracted target lemma. *)
Lemma readerT_map_comp :
    forall A B C (f : B -> C) (g : A -> B) (r : @readerT S m A),
      readerT_map f (readerT_map g r) =
      readerT_map (fun x : A => f (g x)) r.
  Proof.
    intros A B C f g r.
    apply readerT_eq.
    intro s.
    unfold readerT_map, readerT_bind, readerT_ret.
    simpl.
    rewrite bind_assoc.
    apply (f_equal (fun k => bind (runReaderT r s) k)).
    apply functional_extensionality.
    intro a.
    rewrite bind_ret_l.
    reflexivity.
  Qed.

End ReaderTLaws.
End CoqLoad_35cec9986c08.
