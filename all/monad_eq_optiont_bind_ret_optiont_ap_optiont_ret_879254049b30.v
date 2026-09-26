(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: optionT_ap_interchange
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_879254049b30.
Require Import ExtLib.Structures.Monads.

Import MonadNotation.

Set Implicit Arguments.

Set Contextual Implicit.

Generalizable All Variables.

Section OptionT.

Context {m : Type -> Type}.

Inductive optionT (a : Type) : Type :=
| mkOptionT { unOptionT : m (option a) }.

Arguments mkOptionT {a} _.

Definition unOptionT {a} (x : optionT a) : m (option a) :=
  match x with
  | mkOptionT y => y
  end.

Lemma optionT_eq :
  forall A (x y : optionT A),
    unOptionT x = unOptionT y ->
    x = y.
Proof.
  intros A [x] [y] H.
  simpl in H.
  subst.
  reflexivity.
Qed.

Definition map_option {A B} (f : A -> B) (o : option A) : option B :=
  match o with
  | None => None
  | Some x => Some (f x)
  end.

Section WithMonad.

Context {Monad_m : Monad m}.

Definition optionT_ret {A} (x : A) : optionT A :=
  mkOptionT (ret (Some x)).

Definition optionT_fail {A} : optionT A :=
  mkOptionT (ret None).

Definition optionT_bind {A B} (x : optionT A) (f : A -> optionT B) : optionT B :=
  mkOptionT
    (bind (unOptionT x)
          (fun ox =>
             match ox with
             | None => ret None
             | Some a => unOptionT (f a)
             end)).

Definition optionT_map {A B} (f : A -> B) (x : optionT A) : optionT B :=
  optionT_bind x (fun a => optionT_ret (f a)).

Definition liftOptionT {A} (x : m A) : optionT A :=
  mkOptionT (bind x (fun a => ret (Some a))).

Definition optionT_ap {A B} (ff : optionT (A -> B)) (fx : optionT A) : optionT B :=
  optionT_bind ff (fun f => optionT_map f fx).

Definition optionT_orElse {A} (x y : optionT A) : optionT A :=
  mkOptionT
    (bind (unOptionT x)
          (fun ox =>
             match ox with
             | None => unOptionT y
             | Some a => ret (Some a)
             end)).

Section WithMonadLaws.

Hypothesis bind_ret_l :
  forall A B (a : A) (f : A -> m B),
    bind (ret a) f = f a.

Hypothesis bind_ret_r :
  forall A (x : m A),
    bind x (@ret m Monad_m A) = x.

Hypothesis bind_assoc :
  forall A B C (x : m A) (f : A -> m B) (g : B -> m C),
    bind (bind x f) g = bind x (fun a => bind (f a) g).

Hypothesis bind_congr :
  forall A B (x : m A) (f g : A -> m B),
    (forall a, f a = g a) ->
    bind x f = bind x g.

Lemma optionT_bind_congr :
  forall A B (x : optionT A) (f g : A -> optionT B),
    (forall a, f a = g a) ->
    optionT_bind x f = optionT_bind x g.
Proof.
  intros A B [x] f g Hfg.
  apply optionT_eq.
  simpl.
  unfold optionT_bind.
  simpl.
  apply bind_congr.
  intros [a | ].
  - simpl. rewrite Hfg. reflexivity.
  - reflexivity.
Qed.

Lemma optionT_bind_ret_l :
  forall A B (a : A) (f : A -> optionT B),
    optionT_bind (optionT_ret a) f = f a.
Proof.
  intros A B a f.
  apply optionT_eq.
  unfold optionT_bind, optionT_ret.
  simpl.
  rewrite bind_ret_l.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma optionT_ap_interchange :
  forall A B (u : optionT (A -> B)) (y : A),
    optionT_ap u (optionT_ret y) =
    optionT_ap (optionT_ret (fun f => f y)) u.
Proof.
  intros A B u y.
  unfold optionT_ap.
  rewrite optionT_bind_ret_l.
  unfold optionT_map.
  apply optionT_bind_congr.
  intro f.
  apply (optionT_bind_ret_l (A := A) (B := B) (a := y)
           (f := fun a => optionT_ret (f a))).
Qed.

End WithMonadLaws.
End WithMonad.
End OptionT.
End CoqLoad_879254049b30.
