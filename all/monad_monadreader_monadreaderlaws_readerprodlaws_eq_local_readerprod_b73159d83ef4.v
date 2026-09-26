(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_26_theories_Structures_MonadReader.v
   Target lemma: ReaderProd_local_composition
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b73159d83ef4.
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

End BasicAsksLemmas.

Section AsksLemmasWithMonadLaws.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

Context {T : Type}.

Context {MR : MonadReader T m}.

End AsksLemmasWithMonadLaws.

Section ReaderLawTheorems.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {ML : MonadLaws m}.

Context {T : Type}.

Context {MR : MonadReader T m}.

Context {MRL : MonadReaderLaws T m}.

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


(* Extracted target lemma. *)
Lemma ReaderProd_local_composition :
  forall A (u1 u2 : S -> S) (c : m A),
    @local S m (ReaderProd f g) A u1
      (@local S m (ReaderProd f g) A u2 c) =
    @local S m (ReaderProd f g) A (fun x => u2 (u1 x)) c.
Proof.
  intros A u1 u2 c.
  change
    (@local T m MR A (fun t => g (u1 (f t)) t)
       (@local T m MR A (fun t => g (u2 (f t)) t) c) =
     @local T m MR A (fun t => g (u2 (u1 (f t))) t) c).
  transitivity
    (@local T m MR A
       (fun t => (fun s => g (u2 (f s)) s) ((fun s => g (u1 (f s)) s) t)) c).
  - apply local_composition_law.
  - apply local_extensionality_law.
    intro t.
    cbn.
    rewrite readerprod_get_put_law.
    apply readerprod_put_put_law.
Qed.

End ReaderProdLemmas.
End CoqLoad_b73159d83ef4.
