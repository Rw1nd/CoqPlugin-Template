(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: map_option_comp
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4c477eebc163.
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
Lemma map_option_comp :
  forall A B C (f : A -> B) (g : B -> C) (o : option A),
    map_option g (map_option f o) = map_option (fun x => g (f x)) o.
Proof.
  intros A B C f g [x | ].
  - reflexivity.
  - reflexivity.
Qed.

End OptionT.
End CoqLoad_4c477eebc163.
