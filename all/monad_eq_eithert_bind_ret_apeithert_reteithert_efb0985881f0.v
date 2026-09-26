(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_44_theories_Data_Monads_EitherMonad.v
   Target lemma: apEitherT_identity
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efb0985881f0.
Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Monoid.

Import MonadNotation.

Require Import Coq.Logic.FunctionalExtensionality.

Section EitherT.

Context {m : Type -> Type}.

Context {T : Type}.

Context {M : Monad m}.

Inductive eitherT (A : Type) : Type :=
| mkEitherT : m (sum T A) -> eitherT A.

Definition unEitherT {A : Type} (x : eitherT A) : m (sum T A) :=
  match x with
  | mkEitherT _ u => u
  end.

Arguments mkEitherT {A} _.

Arguments unEitherT {A} _.

Definition retEitherT {A : Type} (a : A) : eitherT A :=
  mkEitherT (ret (inr a)).

Definition bindEitherT {A B : Type} (x : eitherT A) (k : A -> eitherT B) : eitherT B :=
  mkEitherT
    (bind (unEitherT x)
       (fun v =>
          match v with
          | inl t => ret (inl t)
          | inr a => unEitherT (k a)
          end)).

Definition mapEitherT {A B : Type} (f : A -> B) (x : eitherT A) : eitherT B :=
  bindEitherT x (fun a => retEitherT (f a)).

Definition apEitherT {A B : Type} (f : eitherT (A -> B)) (x : eitherT A) : eitherT B :=
  bindEitherT f (fun g => bindEitherT x (fun a => retEitherT (g a))).

Definition throwEitherT {A : Type} (t : T) : eitherT A :=
  mkEitherT (ret (inl t)).

Definition catchEitherT {A : Type} (x : eitherT A) (h : T -> eitherT A) : eitherT A :=
  mkEitherT
    (bind (unEitherT x)
       (fun v =>
          match v with
          | inl t => unEitherT (h t)
          | inr a => ret (inr a)
          end)).

Definition liftEitherT {A : Type} (x : m A) : eitherT A :=
  mkEitherT (bind x (fun a => ret (inr a))).

Definition composeEither {A B C : Type} (g : B -> C) (f : A -> B) (a : A) : C :=
  g (f a).

Lemma unEitherT_inj :
  forall A (x y : eitherT A),
    unEitherT x = unEitherT y -> x = y.
Proof.
  intros A [x] [y] H.
  simpl in H.
  subst.
  reflexivity.
Qed.

Section EitherTLaws.

Hypothesis bind_ret_l :
  forall A B (a : A) (f : A -> m B),
    bind (ret a) f = f a.

Hypothesis bind_ret_r :
  forall A (x : m A),
    bind x (fun a => ret a) = x.

Hypothesis bind_assoc :
  forall A B C (x : m A) (f : A -> m B) (g : B -> m C),
    bind (bind x f) g = bind x (fun a => bind (f a) g).

Lemma bindEitherT_ret_l :
  forall A B (a : A) (k : A -> eitherT B),
    bindEitherT (retEitherT a) k = k a.
Proof.
  intros A B a k.
  apply unEitherT_inj.
  unfold bindEitherT, retEitherT.
  simpl.
  rewrite bind_ret_l.
  reflexivity.
Qed.

Lemma bindEitherT_ret_r :
  forall A (x : eitherT A),
    bindEitherT x retEitherT = x.
Proof.
  intros A x.
  apply unEitherT_inj.
  destruct x as [x].
  unfold bindEitherT, retEitherT.
  simpl.
  replace
    (fun v : sum T A =>
       match v with
       | inl t => ret (inl t)
       | inr a => ret (inr a)
       end)
    with (fun v : sum T A => @ret m M (sum T A) v).
  2:{
    apply functional_extensionality.
    intro v.
    destruct v as [t | a].
    - reflexivity.
    - reflexivity.
  }
  apply bind_ret_r.
Qed.


(* Extracted target lemma. *)
Lemma apEitherT_identity :
  forall A (x : eitherT A),
    apEitherT (retEitherT (fun a : A => a)) x = x.
Proof.
  intros A x.
  unfold apEitherT.
  rewrite bindEitherT_ret_l.
  change (bindEitherT x retEitherT = x).
  apply bindEitherT_ret_r.
Qed.

End EitherTLaws.
End EitherT.
End CoqLoad_efb0985881f0.
