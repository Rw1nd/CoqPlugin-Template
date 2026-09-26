(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_26_theories_Structures_MonadReader.v
   Target lemma: ReaderProd_local_asks
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d278a73e87a3.
Require Import ExtLib.Structures.Monad.

Require Import Coq.Logic.FunctionalExtensionality.

Class MonadReader (T : Type) (m : Type -> Type) : Type :=
{
  local : forall {U : Type}, (T -> T) -> m U -> m U;
  ask : m T
}.

Definition asks
  {m : Type -> Type} {M : Monad m}
  {T : Type} {MR : MonadReader T m}
  {U : Type} (f : T -> U) : m U :=
  bind ask (fun x => ret (f x)).

Definition ReaderProd
  {m : Type -> Type} {M : Monad m}
  {T S : Type} {MR : MonadReader T m}
  (f : T -> S) (g : S -> T -> T) : MonadReader S m :=
{|
  ask := @asks m M T MR S f;
  local := fun U up (c : m U) => @local T m MR U (fun t => g (up (f t)) t) c
|}.

Class MonadLaws (m : Type -> Type) {M : Monad m} : Prop :=
{
  monad_left_identity :
    forall A B (a : A) (k : A -> m B),
      bind (ret a) k = k a;
  monad_right_identity :
    forall A (ma : m A),
      bind ma (@ret m M A) = ma;
  monad_associativity :
    forall A B C (ma : m A) (k : A -> m B) (h : B -> m C),
      bind (bind ma k) h = bind ma (fun a => bind (k a) h)
}.

Class MonadReaderLaws
  (T : Type) (m : Type -> Type)
  {M : Monad m} {MR : MonadReader T m} : Prop :=
{
  local_extensionality_law :
    forall A (u v : T -> T) (c : m A),
      (forall x, u x = v x) ->
      local u c = local v c;
  local_identity_law :
    forall A (c : m A),
      local (fun x => x) c = c;
  local_composition_law :
    forall A (u1 u2 : T -> T) (c : m A),
      local u1 (local u2 c) = local (fun x => u2 (u1 x)) c;
  local_return_law :
    forall A (u : T -> T) (x : A),
      local u (ret x) = ret x;
  local_bind_law :
    forall A B (u : T -> T) (ma : m A) (k : A -> m B),
      local u (bind ma k) =
      bind (local u ma) (fun a => local u (k a));
  local_ask_law :
    forall (u : T -> T),
      local u ask = asks u
}.

Class ReaderProdLaws {T S : Type} (f : T -> S) (g : S -> T -> T) : Prop :=
{
  readerprod_get_put_law :
    forall s t, f (g s t) = s;
  readerprod_put_get_law :
    forall t, g (f t) t = t;
  readerprod_put_put_law :
    forall s1 s2 t, g s2 (g s1 t) = g s2 t
}.

Section MonadLawTheorems.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

End MonadLawTheorems.

Section BasicAsksLemmas.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {T : Type}.

Context {MR : MonadReader T m}.

Lemma asks_ext :
  forall U (f g : T -> U),
    (forall x, f x = g x) ->
    asks f = asks g.
Proof.
  intros U f g Hfg.
  unfold asks.
  f_equal.
  extensionality x.
  now rewrite Hfg.
Qed.

End BasicAsksLemmas.

Section AsksLemmasWithMonadLaws.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

Context {T : Type}.

Context {MR : MonadReader T m}.

Lemma asks_pure_compose :
  forall U V (f : T -> U) (h : U -> V),
    bind (asks f) (fun u => ret (h u)) =
    asks (fun x => h (f x)).
Proof.
  intros U V f h.
  unfold asks.
  rewrite monad_associativity.
  f_equal.
  extensionality x.
  rewrite monad_left_identity.
  reflexivity.
Qed.

End AsksLemmasWithMonadLaws.

Section ReaderLawTheorems.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

Context {T : Type}.

Context {MR : MonadReader T m}.

Context {MRL : MonadReaderLaws T m}.

Lemma local_asks :
  forall U (u : T -> T) (h : T -> U),
    local u (asks h) = asks (fun x => h (u x)).
Proof.
  intros U u h.
  unfold asks at 1.
  rewrite local_bind_law.
  rewrite local_ask_law.
  assert (Hret : (fun x : T => local u (ret (h x))) = (fun x : T => ret (h x))).
  {
    extensionality x.
    apply local_return_law.
  }
  rewrite Hret.
  apply asks_pure_compose.
Qed.

End ReaderLawTheorems.

Section ReaderProdLemmas.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

Context {T S : Type}.

Context {MR : MonadReader T m}.

Context {MRL : MonadReaderLaws T m}.

Context (f : T -> S).

Context (g : S -> T -> T).

Context {RPL : ReaderProdLaws f g}.

Lemma ReaderProd_asks_unfold :
  forall U (h : S -> U),
    @asks m M S (ReaderProd f g) U h =
    @asks m M T MR U (fun t => h (f t)).
Proof.
  intros U h.
  unfold asks at 1.
  change
    (bind (@asks m M T MR S f) (fun x : S => ret (h x)) =
     @asks m M T MR U (fun t => h (f t))).
  apply asks_pure_compose.
Qed.


(* Extracted target lemma. *)
Lemma ReaderProd_local_asks :
  forall U (u : S -> S) (h : S -> U),
    @local S m (ReaderProd f g) U u (@asks m M S (ReaderProd f g) U h) =
    @asks m M S (ReaderProd f g) U (fun s => h (u s)).
Proof.
  intros U u h.
  rewrite (ReaderProd_asks_unfold U h).
  rewrite (ReaderProd_asks_unfold U (fun s => h (u s))).
  change
    (@local T m MR U (fun t => g (u (f t)) t)
       (@asks m M T MR U (fun t => h (f t))) =
     @asks m M T MR U (fun t => h (u (f t)))).
  rewrite local_asks.
  apply asks_ext.
  intro t.
  rewrite readerprod_get_put_law.
  reflexivity.
Qed.

End ReaderProdLemmas.
End CoqLoad_d278a73e87a3.
