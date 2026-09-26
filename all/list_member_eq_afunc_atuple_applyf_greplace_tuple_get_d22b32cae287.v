(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_28_theories_Generic_Func.v
   Target lemma: replace_with_current
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d22b32cae287.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import Coq.Logic.FunctionalExtensionality.

Require Import ExtLib.Generic.Func.

Definition AFunc := ExtLib.Generic.Func.asFunc.

Definition ATuple := ExtLib.Generic.Func.asTuple.

Definition GGet := @ExtLib.Generic.Func.get.

Definition GUnder := @ExtLib.Generic.Func.under.

Definition GReplace := @ExtLib.Generic.Func.replace.

Definition GUncurry := @ExtLib.Generic.Func.uncurry.

Definition APi := ExtLib.Generic.Func.asPi.

Definition GCombine := @ExtLib.Generic.Func.combine.

Definition GConst := @ExtLib.Generic.Func.const.

Definition GCurry := @ExtLib.Generic.Func.curry.

Definition ApplyF := @ExtLib.Generic.Func.applyF.

Fixpoint tuple_get {D T} (m : member T D) : ATuple D -> T :=
  match m in member _ ps return ATuple ps -> T with
  | MZ _ _ => fun t => fst t
  | MN _ m' => fun t => tuple_get m' (snd t)
  end.

Fixpoint tuple_replace {D T} (m : member T D) (v : T) : ATuple D -> ATuple D :=
  match m in member _ ps return ATuple ps -> ATuple ps with
  | MZ _ _ => fun t => (v, snd t)
  | MN _ m' => fun t => (fst t, tuple_replace m' v (snd t))
  end.

Fixpoint asPi_to_tuple
  (ps : list Type)
  (F : (forall U, AFunc ps U -> U) -> Type)
  {struct ps}
  : APi ps F -> forall t : ATuple ps, F (fun U (f : AFunc ps U) => ApplyF ps U f t) :=
  match ps as ps return
        forall F : (forall U, AFunc ps U -> U) -> Type,
          APi ps F -> forall t : ATuple ps, F (fun U (f : AFunc ps U) => ApplyF ps U f t)
  with
  | nil =>
      fun F p t =>
        match t return F (fun U (f : AFunc nil U) => ApplyF nil U f t) with
        | tt => p
        end
  | A :: ps' =>
      fun F H t =>
        match t as t0
              return F (fun U (f : AFunc (A :: ps') U) => ApplyF (A :: ps') U f t0)
        with
        | (x, xs) =>
            asPi_to_tuple ps'
              (fun App => F (fun U (f : AFunc (A :: ps') U) => App U (f x)))
              (H x) xs
        end
  end F.

Fixpoint tuple_to_asPi
  (ps : list Type)
  (F : (forall U, AFunc ps U -> U) -> Type)
  {struct ps}
  : (forall t : ATuple ps, F (fun U (f : AFunc ps U) => ApplyF ps U f t)) -> APi ps F :=
  match ps as ps return
        forall F : (forall U, AFunc ps U -> U) -> Type,
          (forall t : ATuple ps, F (fun U (f : AFunc ps U) => ApplyF ps U f t)) -> APi ps F
  with
  | nil =>
      fun F H => H tt
  | A :: ps' =>
      fun F H x =>
        tuple_to_asPi ps'
          (fun App => F (fun U (f : AFunc (A :: ps') U) => App U (f x)))
          (fun xs => H (x, xs))
  end F.

Lemma tuple_replace_self :
  forall D T (m : member T D) (t : ATuple D),
    tuple_replace m (tuple_get m t) t = t.
Proof.
  induction m; intros t.
  - destruct t as [x xs]. cbn. reflexivity.
  - destruct t as [x xs]. cbn. f_equal. apply IHm.
Qed.

Theorem applyF_replace :
  forall D T U (m : member T D) (v : T)
         (f : AFunc D U) (t : ATuple D),
    ApplyF D U (GReplace D T U m v f) t =
    ApplyF D U f (tuple_replace m v t).
Proof.
  induction m; intros v f t.
  - destruct t as [x xs]. cbn. reflexivity.
  - destruct t as [x xs]. cbn. apply IHm.
Qed.


(* Extracted target lemma. *)
Theorem replace_with_current :
  forall D T U (m : member T D) (f : AFunc D U) (t : ATuple D),
    ApplyF D U (GReplace D T U m (tuple_get m t) f) t =
    ApplyF D U f t.
Proof.
  intros D T U m f t.
  rewrite (applyF_replace D T U m (tuple_get m t) f t).
  rewrite (tuple_replace_self D T m t).
  reflexivity.
Qed.

End CoqLoad_d22b32cae287.
