(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_28_theories_Generic_Func.v
   Target lemma: get_projection
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_26d44d267f12.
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

Lemma applyF_const :
  forall D R (r : R) (t : ATuple D),
    ApplyF D R (GConst D R r) t = r.
Proof.
  induction D as [|A D IHD]; intros R r t.
  - destruct t. reflexivity.
  - destruct t as [x xs]. cbn. apply IHD.
Qed.

Lemma applyF_uncurry :
  forall D R (f : ATuple D -> R) (t : ATuple D),
    ApplyF D R (GUncurry D R f) t = f t.
Proof.
  induction D as [|A D IHD]; intros R f t.
  - destruct t. reflexivity.
  - destruct t as [x xs]. cbn. apply IHD.
Qed.

Theorem applyF_get :
  forall D R T (m : member T D)
         (F : T -> AFunc D R) (t : ATuple D),
    ApplyF D R (GGet D R T m F) t =
    ApplyF D R (F (tuple_get m t)) t.
Proof.
  induction m; intros F t.
  - destruct t as [x xs]. cbn. reflexivity.
  - destruct t as [x xs]. cbn. apply IHm.
Qed.

Theorem applyF_get_const :
  forall D T (m : member T D) (t : ATuple D),
    ApplyF D T (GGet D T T m (fun x => GConst D T x)) t = tuple_get m t.
Proof.
  intros D T m t.
  rewrite (applyF_get D T T m (fun x => GConst D T x) t).
  rewrite (applyF_const D T (tuple_get m t) t).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem get_projection :
  forall D T (m : member T D),
    GGet D T T m (fun x => GConst D T x) = GUncurry D T (tuple_get m).
Proof.
  intros D T m.
  apply asFunc_ext. intro t.
  rewrite (applyF_get_const D T m t).
  rewrite (applyF_uncurry D T (tuple_get m) t).
  reflexivity.
Qed.

End CoqLoad_26d44d267f12.
