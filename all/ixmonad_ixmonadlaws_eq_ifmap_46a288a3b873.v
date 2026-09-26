(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_63_theories_Structures_IXMonad.v
   Target lemma: ifmap_composition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_46a288a3b873.
Require Import ExtLib.Structures.Monad.

Import Applicative.

Require Import Coq.Logic.FunctionalExtensionality.

Set Universe Polymorphism.

Set Implicit Arguments.

Class IxMonad@{d c}
  (m : Type@{d} -> Type@{d} -> Type@{c} -> Type@{c}) : Type := {
  iret : forall {i : Type@{d}} {a : Type@{d}}, a -> m i i a;
  ibind :
    forall {i j k a b : Type@{d}},
      m i j a -> (a -> m j k b) -> m i k b
}.

Arguments iret {m _ i a} _.

Arguments ibind {m _ i j k a b} _ _.

Class IxMonadLaws
  (m : Type -> Type -> Type -> Type)
  `{IxMonad m} : Type := {
  ix_left_identity_law :
    forall {i k a b} (x : a) (f : a -> m i k b),
      ibind (iret (i := i) x) f = f x;
  ix_right_identity_law :
    forall {i j a} (u : m i j a),
      ibind u (fun x => iret (i := j) x) = u;
  ix_associativity_law :
    forall {i j k l a b r}
           (u : m i j a)
           (f : a -> m j k b)
           (g : b -> m k l r),
      ibind (ibind u f) g = ibind u (fun x => ibind (f x) g)
}.

Class IxHoare
  (m : Type -> Type -> Type -> Type)
  `{IxMonad m} : Type := {
  ixtriple : forall {i j a}, (i -> Prop) -> m i j a -> (a -> j -> Prop) -> Prop;
  ixtriple_ret_law :
    forall {i a} (P : i -> Prop) (x : a) (Q : a -> i -> Prop),
      (forall s, P s -> Q x s) ->
      ixtriple P (iret (i := i) x) Q;
  ixtriple_bind_law :
    forall {i j k a b}
           (P : i -> Prop)
           (Q : a -> j -> Prop)
           (R : b -> k -> Prop)
           (u : m i j a)
           (f : a -> m j k b),
      ixtriple P u Q ->
      (forall x, ixtriple (Q x) (f x) R) ->
      ixtriple P (ibind u f) R;
  ixtriple_consequence_law :
    forall {i j a}
           (P P' : i -> Prop)
           (Q Q' : a -> j -> Prop)
           (u : m i j a),
      ixtriple P u Q ->
      (forall s, P' s -> P s) ->
      (forall x s, Q x s -> Q' x s) ->
      ixtriple P' u Q'
}.

Arguments ixtriple {m _ _ i j a} _ _ _.

Class IxRefine
  (m : Type -> Type -> Type -> Type)
  `{IxMonad m} : Type := {
  ixrefines : forall {i j a}, m i j a -> m i j a -> Prop;
  ixrefines_refl_law :
    forall {i j a} (u : m i j a),
      ixrefines u u;
  ixrefines_trans_law :
    forall {i j a} (u v w : m i j a),
      ixrefines u v ->
      ixrefines v w ->
      ixrefines u w;
  ixrefines_bind_law :
    forall {i j k a b}
           (u1 u2 : m i j a)
           (f1 f2 : a -> m j k b),
      ixrefines u1 u2 ->
      (forall x, ixrefines (f1 x) (f2 x)) ->
      ixrefines (ibind u1 f1) (ibind u2 f2)
}.

Arguments ixrefines {m _ _ i j a} _ _.

Definition iseq {m} `{IxMonad m} {i j k a b}
  (u : m i j a) (v : m j k b) : m i k b :=
  ibind u (fun _ => v).

Arguments iseq {m _ i j k a b} _ _.

Definition ikcompose {m} `{IxMonad m} {i j k a b c}
  (f : a -> m i j b) (g : b -> m j k c) : a -> m i k c :=
  fun x => ibind (f x) g.

Arguments ikcompose {m _ i j k a b c} _ _ _.

Definition ifmap {m} `{IxMonad m} {i j a b}
  (f : a -> b) (u : m i j a) : m i j b :=
  ibind u (fun x => iret (i := j) (f x)).

Arguments ifmap {m _ i j a b} _ _.

Definition ix_transport {A : Type} (P : A -> Type)
  {x y : A} (e : x = y) (u : P x) : P y :=
  match e with
  | eq_refl => u
  end.

Definition ix_transport2 {A B : Type} (P : A -> B -> Type)
  {x x' : A} {y y' : B}
  (ex : x = x') (ey : y = y') (u : P x y) : P x' y' :=
  match ex with
  | eq_refl =>
      match ey with
      | eq_refl => u
      end
  end.

Definition ix_preserves_invariant {m} `{IxMonad m} `{IxHoare m}
  {i j a} (I : i -> Prop) (J : j -> Prop) (u : m i j a) : Prop :=
  ixtriple I u (fun _ => J).

Section IxMonad_Basic.

Context {m} {IM : IxMonad m}.

Lemma ibind_congr_r :
    forall {i j k a b}
           (u : m i j a)
           (f g : a -> m j k b),
      f = g ->
      ibind u f = ibind u g.
  Proof.
    intros.
    subst.
    reflexivity.
  Qed.

Lemma ibind_pointwise_congr :
    forall {i j k a b}
           (u : m i j a)
           (f g : a -> m j k b),
      (forall x, f x = g x) ->
      ibind u f = ibind u g.
  Proof.
    intros.
    apply ibind_congr_r.
    apply functional_extensionality.
    intro x.
    apply H.
  Qed.

End IxMonad_Basic.

Section IxMonad_Law_Theory.

Context {m} {IM : IxMonad m} {IL : IxMonadLaws}.

Lemma ixmonad_left_identity :
    forall {i k a b} (x : a) (f : a -> m i k b),
      ibind (iret (i := i) x) f = f x.
  Proof.
    intros.
    apply ix_left_identity_law.
  Qed.

Lemma ixmonad_associativity :
    forall {i j k l a b r}
           (u : m i j a)
           (f : a -> m j k b)
           (g : b -> m k l r),
      ibind (ibind u f) g = ibind u (fun x => ibind (f x) g).
  Proof.
    intros.
    apply ix_associativity_law.
  Qed.


(* Extracted target lemma. *)
Lemma ifmap_composition :
    forall {i j a b c} (f : a -> b) (g : b -> c) (u : m i j a),
      ifmap g (ifmap f u) = ifmap (fun x => g (f x)) u.
  Proof.
    intros.
    unfold ifmap.
    rewrite (ixmonad_associativity u
               (fun x : a => iret (i := j) (f x))
               (fun y : b => iret (i := j) (g y))).
    apply ibind_pointwise_congr.
    intro x.
    apply (ixmonad_left_identity (i := j) (k := j) (f x)
      (fun y => iret (i := j) (g y))).
  Qed.

End IxMonad_Law_Theory.
End CoqLoad_46a288a3b873.
