(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: mkOptionT_unOptionT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5319ceced907.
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
Lemma mkOptionT_unOptionT :
  forall A (x : optionT A),
    mkOptionT (unOptionT x) = x.
Proof.
  intros A [x].
  reflexivity.
Qed.

End OptionT.
End CoqLoad_5319ceced907.
