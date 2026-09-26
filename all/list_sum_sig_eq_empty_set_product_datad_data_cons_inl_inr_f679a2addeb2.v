(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_37_theories_Generic_Ind.v
   Target lemma: dataD_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f679a2addeb2.
From Stdlib Require Import List String.

Require Import ExtLib.Structures.CoMonad.

Require Import ExtLib.Programming.Show.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import ExtLib.Structures.Monads.

From Stdlib Require Import FunctionalExtensionality.

Require Import ExtLib.Generic.Ind.

Import ListNotations.

Definition rec_productD (T : Type) (c : Type -> Type) (p : product) : Type :=
  fold_right
    (fun x acc =>
       (match x with
        | Inj t => t
        | Self => c T
        end) -> acc)
    (c T) p.

Fixpoint curry_product {M T : Type} (p : product) :
  (@data M p -> T) -> @func M T p :=
  match p as p return (@data M p -> T) -> @func M T p with
  | [] => fun f => f tt
  | x :: xs => fun f a => curry_product xs (fun rest => f (a, rest))
  end.

Fixpoint uncurry_product {M T : Type} (p : product) :
  @func M T p -> @data M p -> T :=
  match p as p return @func M T p -> @data M p -> T with
  | [] => fun f _ => f
  | x :: xs => fun f d => uncurry_product xs (f (fst d)) (snd d)
  end.

Section DenotationFacts.

Context {M : Type}.

End DenotationFacts.

Section FunctionAndMatchFacts.

Context {M T : Type}.

End FunctionAndMatchFacts.

Section ResolveFacts.

End ResolveFacts.

Section StructuralFacts.

Context {M : Type}.


(* Extracted target lemma. *)
Lemma dataD_cons_inv :
    forall p ps (d : @dataD M (p :: ps)),
      ({ x : @data M p | d = inl x } + { xs : @dataD M ps | d = inr xs })%type.
  Proof.
    intros p ps [x | xs].
    - left. exists x. reflexivity.
    - right. exists xs. reflexivity.
  Qed.

End StructuralFacts.
End CoqLoad_f679a2addeb2.
