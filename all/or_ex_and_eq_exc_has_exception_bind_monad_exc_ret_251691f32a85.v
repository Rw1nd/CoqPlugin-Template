(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_86_theories_Structures_MonadExc.v
   Target lemma: exc_bind_has_exception_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_251691f32a85.
Require Import ExtLib.Structures.Monad.

Class MonadExc (E : Type) (m : Type -> Type) : Type :=
{
  raise : forall {T}, E -> m T;
  catch : forall {T}, m T -> (E -> m T) -> m T
}.

Definition exc (E : Type) (T : Type) : Type := sum E T.

Global Instance Monad_exc (E : Type) : Monad (exc E) :=
{
  ret := fun T x => inr x;
  bind := fun T U c k =>
    match c with
    | inl e => inl e
    | inr x => k x
    end
}.

Global Instance MonadExc_exc (E : Type) : MonadExc E (exc E) :=
{
  raise := fun T e => inl e;
  catch := fun T c h =>
    match c with
    | inl e => h e
    | inr x => inr x
    end
}.

Class MonadExcLaws (E : Type) (m : Type -> Type)
      `{Monad m} `{MonadExc E m} : Prop :=
{
  catch_raise_law :
    forall (T : Type) (e : E) (h : E -> m T),
      catch (@raise E m _ T e) h = h e;

  catch_ret_law :
    forall (T : Type) (x : T) (h : E -> m T),
      catch (ret x) h = ret x;

  catch_reraise_law :
    forall (T : Type) (c : m T),
      catch c (fun e => @raise E m _ T e) = c;

  catch_assoc_law :
    forall (T : Type) (c : m T) (h1 h2 : E -> m T),
      catch (catch c h1) h2 =
      catch c (fun e => catch (h1 e) h2);

  bind_raise_l_law :
    forall (T U : Type) (e : E) (k : T -> m U),
      bind (@raise E m _ T e) k = @raise E m _ U e;

  bind_ret_l_law :
    forall (T U : Type) (x : T) (k : T -> m U),
      bind (ret x) k = k x
}.

Global Instance MonadExcLaws_exc (E : Type) : MonadExcLaws E (exc E).
Proof.
  constructor; intros; simpl.
  - reflexivity.
  - reflexivity.
  - destruct c; reflexivity.
  - destruct c; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Section MonadCongruence.

Context {m : Type -> Type}.

Context `{Monad m}.

End MonadCongruence.

Section MonadExcTheory.

Context {E : Type} {m : Type -> Type}.

Context `{Monad m}.

Context `{MonadExc E m}.

Context `{MonadExcLaws E m}.

End MonadExcTheory.

Section MonadExcCongruence.

Context {E : Type} {m : Type -> Type}.

Context `{MonadExc E m}.

End MonadExcCongruence.

Definition no_exception {E T : Type} (c : exc E T) : Prop :=
  exists x : T, c = @ret (exc E) _ T x.

Definition has_exception {E T : Type} (c : exc E T) : Prop :=
  exists e : E, c = @raise E (exc E) _ T e.

Theorem exc_bind_exception_inv :
  forall (E T U : Type) (c : exc E T) (k : T -> exc E U) (e' : E),
    bind c k = @raise E (exc E) _ U e' ->
    c = @raise E (exc E) _ T e' \/
    exists t : T,
      c = @ret (exc E) _ T t /\
      k t = @raise E (exc E) _ U e'.
Proof.
  intros E T U c k e' H.
  destruct c as [e | t].
  - left. simpl in H. inversion H. reflexivity.
  - right. exists t. simpl in H. split; [reflexivity | exact H].
Qed.


(* Extracted target lemma. *)
Theorem exc_bind_has_exception_inv :
  forall (E T U : Type) (c : exc E T) (k : T -> exc E U),
    has_exception (bind c k) ->
    has_exception c \/
    exists t : T,
      c = @ret (exc E) _ T t /\
      has_exception (k t).
Proof.
  intros E T U c k H.
  destruct H as [e He].
  apply exc_bind_exception_inv in He.
  destruct He as [Hc | [t [Hc Hk]]].
  - left. exists e. exact Hc.
  - right. exists t. split.
    + exact Hc.
    + exists e. exact Hk.
Qed.

End CoqLoad_251691f32a85.
