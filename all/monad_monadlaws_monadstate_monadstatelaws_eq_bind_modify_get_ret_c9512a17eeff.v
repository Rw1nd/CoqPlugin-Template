(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_11_theories_Structures_MonadState.v
   Target lemma: modify_then_get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9512a17eeff.
Require Import ExtLib.Structures.Monad.

Require Import Coq.Logic.FunctionalExtensionality.

Class MonadState (T : Type) (m : Type -> Type) : Type :=
{
  get : m T;
  put : T -> m unit
}.

Definition modify
  {T : Type} {m : Type -> Type} {M : Monad m} {MS : MonadState T m}
  (f : T -> T) : m T :=
  bind get (fun x => bind (put (f x)) (fun _ => ret x)).

Definition gets
  {m : Type -> Type} {M : Monad m}
  {T : Type} {MS : MonadState T m}
  {U : Type} (f : T -> U) : m U :=
  bind get (fun x => ret (f x)).

Definition StateProd
  {m : Type -> Type} {M : Monad m}
  {T S : Type}
  (f : T -> S) (g : S -> T -> T)
  {MS : MonadState T m} : MonadState S m :=
  {|
    get := @gets m M T MS S f;
    put := fun x => bind (@get T m MS) (fun s => @put T m MS (g x s))
  |}.

Class MonadLaws_ (m : Type -> Type) `{Monad m} : Prop :=
{
  monad_left_identity_ :
    forall (A B : Type) (x : A) (k : A -> m B),
      bind (ret x) k = k x;
  monad_right_identity_ :
    forall (A : Type) (c : m A),
      bind c (@ret m _ A) = c;
  monad_associativity_ :
    forall (A B C : Type) (c : m A) (k : A -> m B) (h : B -> m C),
      bind (bind c k) h = bind c (fun x => bind (k x) h)
}.

Class MonadStateLaws_
  (T : Type) (m : Type -> Type)
  `{Monad m} `{MonadState T m} : Prop :=
{
  ms_get_put_ :
    forall (A : Type) (k : unit -> m A),
      bind get (fun s => bind (put s) k) = k tt;
  ms_put_get_ :
    forall (A : Type) (s : T) (k : T -> m A),
      bind (put s) (fun _ => bind get k) =
      bind (put s) (fun _ => k s);
  ms_put_put_ :
    forall (A : Type) (s1 s2 : T) (k : unit -> m A),
      bind (put s1) (fun _ => bind (put s2) k) =
      bind (put s2) k;
  ms_get_get_ :
    forall (A : Type) (k : T -> T -> m A),
      bind get (fun s1 => bind get (fun s2 => k s1 s2)) =
      bind get (fun s => k s s)
}.

Class LensLaws_ {T S : Type}
  (f : T -> S) (g : S -> T -> T) : Prop :=
{
  lens_put_get_ :
    forall (x : S) (t : T), f (g x t) = x;
  lens_get_put_ :
    forall t : T, g (f t) t = t;
  lens_put_put_ :
    forall (x y : S) (t : T), g y (g x t) = g y t
}.

Section DefinitionLemmas.

Context {m : Type -> Type} {M : Monad m}.

Context {T : Type} {MS : MonadState T m}.

End DefinitionLemmas.

Section GenericMonadLemmas.

Context {m : Type -> Type} {M : Monad m}.

Context {ML : MonadLaws_ m}.

Lemma bind_ext
    {A B : Type} (c : m A) (k h : A -> m B) :
    (forall x, k x = h x) ->
    bind c k = bind c h.
  Proof.
    intro H.
    f_equal.
    extensionality x.
    apply H.
  Qed.

End GenericMonadLemmas.

Section GenericStateLemmas.

Context {m : Type -> Type} {M : Monad m}.

Context {ML : MonadLaws_ m}.

Context {T : Type} {MS : MonadState T m}.

Context {MSL : MonadStateLaws_ T m}.

Lemma put_get
    (s : T) :
    bind (put s) (fun _ => get) =
    bind (put s) (fun _ => ret s).
  Proof.
    transitivity
      (bind (put s) (fun _ : unit => bind get (fun x : T => ret x))).
    - apply bind_ext.
      intros [].
      symmetry.
      apply monad_right_identity_.
    - apply ms_put_get_.
  Qed.

Lemma modify_return_new_normal_form
    (f : T -> T) :
    bind (modify f) (fun old => ret (f old)) =
    bind get (fun x => bind (put (f x)) (fun _ => ret (f x))).
  Proof.
    unfold modify.
    rewrite monad_associativity_.
    apply bind_ext.
    intro x.
    rewrite monad_associativity_.
    rewrite monad_left_identity_.
    reflexivity.
  Qed.

Lemma modify_then_get_normal_form
    (f : T -> T) :
    bind (modify f) (fun _ => get) =
    bind get (fun x => bind (put (f x)) (fun _ => ret (f x))).
  Proof.
    unfold modify.
    rewrite monad_associativity_.
    apply bind_ext.
    intro x.
    rewrite monad_associativity_.
    rewrite monad_left_identity_.
    apply put_get.
  Qed.


(* Extracted target lemma. *)
Lemma modify_then_get
    (f : T -> T) :
    bind (modify f) (fun _ => get) =
    bind (modify f) (fun old => ret (f old)).
  Proof.
    rewrite modify_then_get_normal_form.
    rewrite modify_return_new_normal_form.
    reflexivity.
  Qed.

End GenericStateLemmas.
End CoqLoad_c9512a17eeff.
