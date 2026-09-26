(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_81_theories_Structures_MonadFix.v
   Target lemma: wrap_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4fdc48c6fd18.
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

Lemma tuple_fun_ext :
  forall ls R (f g : tuple ls -> R),
    (forall t, f t = g t) ->
    f = g.
Proof.
  intros ls R f g H.
  apply functional_extensionality.
  intro t.
  apply H.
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

Lemma wrap_injective :
  forall ls R (f g : tuple ls -> R),
    wrap ls R f = wrap ls R g ->
    f = g.
Proof.
  intros ls R f g H.
  apply tuple_fun_ext.
  intro t.
  pose proof (f_equal (fun h => apply ls R h t) H) as E.
  cbn in E.
  (* Rewrite both sides using the defining behavior of `apply` over `wrap`. *)
  rewrite (apply_wrap ls R f t) in E.
  rewrite (apply_wrap ls R g t) in E.
  exact E.
Qed.


(* Extracted target lemma. *)
Theorem wrap_eq_iff :
  forall ls R (f g : tuple ls -> R),
    wrap ls R f = wrap ls R g <-> f = g.
Proof.
  intros ls R f g.
  split.
  - apply wrap_injective.
  - intro H.
    subst.
    reflexivity.
Qed.

End CoqLoad_4fdc48c6fd18.
