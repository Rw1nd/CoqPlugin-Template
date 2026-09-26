(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: option_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7b2e269f416d.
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


(* Extracted target lemma. *)
Lemma option_cases :
  forall A (o : option A),
    o = None \/ exists x, o = Some x.
Proof.
  intros A [x | ].
  - right. exists x. reflexivity.
  - left. reflexivity.
Qed.

End OptionT.
End CoqLoad_7b2e269f416d.
