(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_28_theories_Generic_Func.v
   Target lemma: replace_combine
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fabb85d54c71.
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
Theorem replace_combine :
  forall T U V W (join : T -> U -> V) D
         (m : member W D) (v : W)
         (a : AFunc D T) (b : AFunc D U),
    GReplace D W V m v (GCombine T U V join D a b) =
    GCombine T U V join D (GReplace D W T m v a) (GReplace D W U m v b).
Proof.
  intros T U V W join D m v a b.
  apply asFunc_ext. intro t.
  rewrite (applyF_replace D W V m v (GCombine T U V join D a b) t).
  rewrite (applyF_combine T U V join D a b (tuple_replace m v t)).
  rewrite (applyF_combine T U V join D (GReplace D W T m v a) (GReplace D W U m v b) t).
  rewrite (applyF_replace D W T m v a t).
  rewrite (applyF_replace D W U m v b t).
  reflexivity.
Qed.

End CoqLoad_fabb85d54c71.
