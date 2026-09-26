(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_2_theories_Structures_MonadPlus.v
   Target lemma: inr_neq_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b90377f22d64.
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


(* Extracted target lemma. *)
Lemma inr_neq_inl :
  forall (A B : Type) (x : A) (y : B),
    @inr A B y <> inl x.
Proof.
  intros A B x y H.
  discriminate H.
Qed.

End CoqLoad_b90377f22d64.
