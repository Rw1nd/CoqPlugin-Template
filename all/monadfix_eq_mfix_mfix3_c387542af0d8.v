(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_81_theories_Structures_MonadFix.v
   Target lemma: mfix3_unfold_fun
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c387542af0d8.
Require Import ExtLib.Structures.Monad.

Require Import Coq.Logic.FunctionalExtensionality.

Fixpoint ftype (ls : list Type) (r : Type) : Type :=
  match ls with
  | nil => r
  | cons l ls => l -> ftype ls r
  end.

Fixpoint tuple (ls : list Type) : Type :=
  match ls with
  | nil => unit
  | cons l ls => (l * tuple ls)%type
  end.

Fixpoint apply (ls : list Type) R {struct ls} : ftype ls R -> tuple ls -> R :=
  match ls as ls return (ftype ls R -> tuple ls -> R) with
  | nil => fun f _ => f
  | cons l ls => fun f t => @apply ls R (f (fst t)) (snd t)
  end.

Fixpoint wrap (ls : list Type) R {struct ls} : (tuple ls -> R) -> ftype ls R :=
  match ls as ls return ((tuple ls -> R) -> ftype ls R) with
  | nil => fun f => f tt
  | cons l ls => fun f => fun x => wrap ls R (fun g => f (x, g))
  end.

Class MonadFix (m : Type -> Type) : Type := {
  mfix :
    forall {T} {U},
      ((T -> m U) -> T -> m U) ->
      T -> m U
}.

Section MonadFixDefinitions.

Context {m : Type -> Type} {MF : MonadFix m}.

Definition mfix2 A B C
    (ff : (A -> B -> m C) -> A -> B -> m C)
    (a : A) (b : B) : m C :=
    let ff' :=
      fun fabp (abp : A * B) =>
        let (a, b) := abp in
        let fab := fun a b => fabp (a, b) in
        ff fab a b in
    mfix ff' (a, b).

Definition mfix3 A B C D
    (ff : (A -> B -> C -> m D) -> A -> B -> C -> m D)
    (a : A) (b : B) (c : C) : m D :=
    let ff' :=
      fun fabcp (abcp : A * B * C) =>
        let (abp, c) := abcp in
        let (a, b) := abp in
        let fabc := fun a b c => fabcp (a, b, c) in
        ff fabc a b c in
    mfix ff' (a, b, c).

Definition mfix_multi (ls : list Type) (R : Type)
    (f : ftype ls (m R) -> ftype ls (m R)) : ftype ls (m R) :=
    @wrap ls (m R)
      (@mfix _ MF (tuple ls) R
         (fun packed => apply ls (m R) (f (wrap ls (m R) packed)))).

End MonadFixDefinitions.

Definition pack2 {A B} (p : A * B) : tuple (cons A (cons B nil)) :=
  (fst p, (snd p, tt)).

Definition unpack2 {A B} (t : tuple (cons A (cons B nil))) : A * B :=
  match t with
  | (a, (b, _)) => (a, b)
  end.

Definition pack3 {A B C} (p : A * B * C)
  : tuple (cons A (cons B (cons C nil))) :=
  match p with
  | ((a, b), c) => (a, (b, (c, tt)))
  end.

Definition unpack3 {A B C} (t : tuple (cons A (cons B (cons C nil))))
  : A * B * C :=
  match t with
  | (a, (b, (c, _))) => ((a, b), c)
  end.

Section MonadFixLemmas.

Context {m : Type -> Type} {MF : MonadFix m}.

Hypothesis mfix_unfold :
    forall (T U : Type) (F : (T -> m U) -> T -> m U) (x : T),
      mfix F x = F (mfix F) x.

Theorem mfix3_unfold :
    forall A B C D
      (ff : (A -> B -> C -> m D) -> A -> B -> C -> m D)
      (a : A) (b : B) (c : C),
      mfix3 A B C D ff a b c = ff (mfix3 A B C D ff) a b c.
  Proof.
    intros A B C D ff a b c.
    unfold mfix3.
    set
      (ff' :=
         fun fabcp (abcp : A * B * C) =>
           let (abp, c0) := abcp in
           let (a0, b0) := abp in
           let fabc := fun a1 b1 c1 => fabcp (a1, b1, c1) in
           ff fabc a0 b0 c0) in *.
    rewrite (mfix_unfold (A * B * C) D ff' (a, b, c)).
    unfold ff'.
    simpl.
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Theorem mfix3_unfold_fun :
    forall A B C D
      (ff : (A -> B -> C -> m D) -> A -> B -> C -> m D),
      mfix3 A B C D ff = ff (mfix3 A B C D ff).
  Proof.
    intros A B C D ff.
    apply functional_extensionality.
    intro a.
    apply functional_extensionality.
    intro b.
    apply functional_extensionality.
    intro c.
    apply mfix3_unfold.
  Qed.

End MonadFixLemmas.
End CoqLoad_c387542af0d8.
