(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_11_theories_Structures_MonadState.v
   Target lemma: StateProd_gets
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28dfdcfa341b.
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

Lemma StateProd_get_unfold
  {m : Type -> Type} {M : Monad m}
  {T S : Type} {MS : MonadState T m}
  (f : T -> S) (g : S -> T -> T) :
  @get S m (StateProd (m := m) (M := M) (T := T) (S := S) f g) =
  @gets m M T MS S f.
Proof.
  reflexivity.
Qed.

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

Lemma gets_compose
    {U V : Type} (f : T -> U) (h : U -> V) :
    bind (gets f) (fun y => ret (h y)) =
    gets (fun x => h (f x)).
  Proof.
    unfold gets at 1 2.
    rewrite monad_associativity_.
    apply bind_ext.
    intro x.
    apply (monad_left_identity_ U V (f x) (fun y => ret (h y))).
  Qed.

End GenericStateLemmas.

Section StateProdLemmas.

Context {m : Type -> Type} {M : Monad m}.

Context {ML : MonadLaws_ m}.

Context {T S : Type} {MS : MonadState T m}.

Context {MSL : MonadStateLaws_ T m}.

Context (f : T -> S) (g : S -> T -> T).

Context {LL : LensLaws_ f g}.

Let SP : MonadState S m :=
    StateProd (m := m) (M := M) (T := T) (S := S) f g.


(* Extracted target lemma. *)
Lemma StateProd_gets
    {U : Type} (h : S -> U) :
    @gets m M S SP U h =
    @gets m M T MS U (fun t => h (f t)).
  Proof.
    unfold SP.
    unfold gets at 1.
    rewrite StateProd_get_unfold.
    apply gets_compose.
  Qed.

End StateProdLemmas.
End CoqLoad_28dfdcfa341b.
