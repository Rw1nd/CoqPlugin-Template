(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_81_theories_Structures_MonadFix.v
   Target lemma: mfix_multi_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ee24b6db55e0.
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

Lemma ftype_ext :
  forall ls R (f g : ftype ls R),
    (forall t, apply ls R f t = apply ls R g t) ->
    f = g.
Proof.
  induction ls as [|A ls IH]; intros R f g H.
  - exact (H tt).
  - apply functional_extensionality.
    intro x.
    apply IH.
    intro t.
    specialize (H (x, t)).
    simpl in H.
    exact H.
Qed.

Lemma apply_wrap :
  forall ls R (f : tuple ls -> R) (t : tuple ls),
    apply ls R (wrap ls R f) t = f t.
Proof.
  induction ls as [|A ls IH]; intros R f t.
  - destruct t.
    reflexivity.
  - destruct t as [x t].
    simpl.
    apply IH.
Qed.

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

Theorem mfix_multi_unfold_pointwise :
    forall ls R
      (f : ftype ls (m R) -> ftype ls (m R))
      (t : tuple ls),
      apply ls (m R) (mfix_multi ls R f) t =
      apply ls (m R) (f (mfix_multi ls R f)) t.
  Proof.
    intros ls R f t.
    unfold mfix_multi.
    set
      (F :=
         fun packed : tuple ls -> m R =>
           apply ls (m R) (f (wrap ls (m R) packed))) in *.
    rewrite apply_wrap.
    rewrite (mfix_unfold (tuple ls) R F t).
    unfold F.
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Theorem mfix_multi_unfold :
    forall ls R
      (f : ftype ls (m R) -> ftype ls (m R)),
      mfix_multi ls R f = f (mfix_multi ls R f).
  Proof.
    intros ls R f.
    apply ftype_ext.
    intro t.
    apply mfix_multi_unfold_pointwise.
  Qed.

End MonadFixLemmas.
End CoqLoad_ee24b6db55e0.
