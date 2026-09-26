(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_28_theories_Generic_Func.v
   Target lemma: combine_uncurry
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d45c02f56dc.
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

Theorem asFunc_ext :
  forall D R (f g : AFunc D R),
    (forall t : ATuple D, ApplyF D R f t = ApplyF D R g t) ->
    f = g.
Proof.
  induction D as [|A D IHD]; intros R f g H.
  - specialize (H tt). cbn in H. exact H.
  - apply functional_extensionality; intro x.
    apply IHD. intro t.
    specialize (H (x, t)). cbn in H. exact H.
Qed.

Lemma applyF_uncurry :
  forall D R (f : ATuple D -> R) (t : ATuple D),
    ApplyF D R (GUncurry D R f) t = f t.
Proof.
  induction D as [|A D IHD]; intros R f t.
  - destruct t. reflexivity.
  - destruct t as [x xs]. cbn. apply IHD.
Qed.

Theorem applyF_under :
  forall D R
         (F : (forall U, AFunc D U -> U) -> R)
         (t : ATuple D),
    ApplyF D R (GUnder D R F) t =
    F (fun U (f : AFunc D U) => ApplyF D U f t).
Proof.
  induction D as [|A D IHD]; intros R F t.
  - destruct t. reflexivity.
  - destruct t as [x xs].
    unfold ApplyF, GUnder.
    cbn.
    exact (IHD R (fun App => F (fun U f => App U (f x))) xs).
Qed.

Lemma applyF_combine :
  forall T U V (join : T -> U -> V) D
         (a : AFunc D T) (b : AFunc D U) (t : ATuple D),
    ApplyF D V (GCombine T U V join D a b) t =
    join (ApplyF D T a t) (ApplyF D U b t).
Proof.
  intros T U V join D a b t.
  unfold GCombine.
  unfold ExtLib.Generic.Func.combine.
  exact (applyF_under D V (fun App => join (App T a) (App U b)) t).
Qed.


(* Extracted target lemma. *)
Theorem combine_uncurry :
  forall T U V (join : T -> U -> V) D
         (a : AFunc D T) (b : AFunc D U),
    GCombine T U V join D a b =
    GUncurry D V (fun t => join (ApplyF D T a t) (ApplyF D U b t)).
Proof.
  intros T U V join D a b.
  apply asFunc_ext. intro t.
  rewrite (applyF_combine T U V join D a b t).
  exact (eq_sym (applyF_uncurry D V (fun t0 => join (ApplyF D T a t0) (ApplyF D U b t0)) t)).
Qed.

End CoqLoad_2d45c02f56dc.
