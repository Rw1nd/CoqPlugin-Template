(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_2_theories_Structures_MonadPlus.v
   Target lemma: bind_collapse_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_37675bc834a8.
Require Import ExtLib.Structures.Monad.

Class MonadPlus (m : Type -> Type) : Type := {
  mplus : forall {A B : Type}, m A -> m B -> m (A + B)%type
}.

Arguments mplus {m} {MonadPlus} {A B} _ _.

Definition mjoin {m : Type -> Type} {M : Monad m}
  {MP : MonadPlus m} {T : Type} (a b : m T) : m T :=
  bind (mplus a b) (fun x => match x with
                             | inl x | inr x => ret x
                             end).

Definition fmap {m : Type -> Type} {M : Monad m}
  {A B : Type} (f : A -> B) (ma : m A) : m B :=
  bind ma (fun x => ret (f x)).

Definition sum_collapse {T : Type} (x : (T + T)%type) : T :=
  match x with
  | inl t => t
  | inr t => t
  end.

Definition sum_swap {A B : Type} (x : (A + B)%type) : (B + A)%type :=
  match x with
  | inl a => inr a
  | inr b => inl b
  end.

Definition sum_assoc_ltr {A B C : Type}
  (x : ((A + B) + C)%type) : (A + (B + C))%type :=
  match x with
  | inl (inl a) => inl a
  | inl (inr b) => inr (inl b)
  | inr c => inr (inr c)
  end.

Definition sum_assoc_rtl {A B C : Type}
  (x : (A + (B + C))%type) : ((A + B) + C)%type :=
  match x with
  | inl a => inl (inl a)
  | inr (inl b) => inl (inr b)
  | inr (inr c) => inr c
  end.

Section EqualityLemmas.

Context {m : Type -> Type}.

Context {M : Monad m}.

Context {MP : MonadPlus m}.

End EqualityLemmas.

Section MonadLawStatements.

Context {m : Type -> Type}.

Context {M : Monad m}.

Hypothesis bind_ret_law :
    forall (A B : Type) (x : A) (k : A -> m B),
      @bind m M A B (@ret m M A x) k = k x.

Hypothesis bind_ret_r_law :
    forall (A : Type) (ma : m A),
      bind ma (@ret m M A) = ma.

Hypothesis bind_assoc_law :
    forall (A B C : Type) (ma : m A) (f : A -> m B) (g : B -> m C),
      bind (bind ma f) g = bind ma (fun x => bind (f x) g).

End MonadLawStatements.

Section CollapseLemmas.

Context {m : Type -> Type}.

Context {M : Monad m}.

Hypothesis bind_ret_law :
    forall (A B : Type) (x : A) (k : A -> m B),
      @bind m M A B (@ret m M A x) k = k x.


(* Extracted target lemma. *)
Lemma bind_collapse_inl :
    forall (T : Type) (x : T),
      @bind m M (T + T)%type T (@ret m M (T + T)%type (inl x))
        (fun s : (T + T)%type =>
           match s with
           | inl y => @ret m M T y
           | inr y => @ret m M T y
           end) = @ret m M T x.
  Proof.
    intros T x.
    apply bind_ret_law.
  Qed.

End CollapseLemmas.
End CoqLoad_37675bc834a8.
