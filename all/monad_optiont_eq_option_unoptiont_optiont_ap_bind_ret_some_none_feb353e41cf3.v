(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: unOptionT_optionT_ap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_feb353e41cf3.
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


(* Extracted target lemma. *)
Lemma unOptionT_optionT_ap :
  forall A B (ff : optionT (A -> B)) (fx : optionT A),
    unOptionT (optionT_ap ff fx) =
    bind (unOptionT ff)
         (fun ofx =>
            match ofx with
            | None => ret None
            | Some f =>
              bind (unOptionT fx)
                   (fun ox =>
                      match ox with
                      | None => ret None
                      | Some x => ret (Some (f x))
                      end)
            end).
Proof.
  reflexivity.
Qed.

End WithMonad.
End OptionT.
End CoqLoad_feb353e41cf3.
