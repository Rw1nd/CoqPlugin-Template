(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_37_theories_Generic_Ind.v
   Target lemma: curry_product_surjective
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b8c30f879709.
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

End StructuralFacts.

Section RecShapeFacts.

Context {M T : Type}.

Variable c : Type -> Type.

End RecShapeFacts.

Section CurryUncurryFacts.

Context {M T : Type}.

Lemma curry_uncurry_product :
    forall p (f : @func M T p),
      curry_product p (uncurry_product p f) = f.
  Proof.
    induction p as [|x xs IH]; intros f.
    - reflexivity.
    - extensionality a.
      simpl.
      replace
        (fun rest : @data M xs => uncurry_product xs (f a) rest)
        with (uncurry_product xs (f a)).
      + apply IH.
      + extensionality rest.
        reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma curry_product_surjective :
    forall p (f : @func M T p),
      exists g : @data M p -> T, curry_product p g = f.
  Proof.
    intros p f.
    exists (uncurry_product p f).
    apply curry_uncurry_product.
  Qed.

End CurryUncurryFacts.
End CoqLoad_b8c30f879709.
