(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: map_option_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a94e2a13dcf.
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


(* Extracted target lemma. *)
Lemma map_option_ext :
  forall A B (f g : A -> B) (o : option A),
    (forall x, f x = g x) ->
    map_option f o = map_option g o.
Proof.
  intros A B f g [x | ] H.
  - simpl. rewrite H. reflexivity.
  - reflexivity.
Qed.

End OptionT.
End CoqLoad_4a94e2a13dcf.
