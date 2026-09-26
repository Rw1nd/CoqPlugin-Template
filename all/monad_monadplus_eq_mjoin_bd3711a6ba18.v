(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_2_theories_Structures_MonadPlus.v
   Target lemma: mjoin_congr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bd3711a6ba18.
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


(* Extracted target lemma. *)
Lemma mjoin_congr :
    forall (T : Type) (a a' b b' : m T),
      a = a' ->
      b = b' ->
      mjoin a b = mjoin a' b'.
  Proof.
    intros T a a' b b' H1 H2.
    subst.
    reflexivity.
  Qed.

End EqualityLemmas.
End CoqLoad_bd3711a6ba18.
