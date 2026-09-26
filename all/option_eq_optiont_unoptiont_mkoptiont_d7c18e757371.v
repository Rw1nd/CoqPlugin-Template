(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: unOptionT_mkOptionT
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7c18e757371.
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
Lemma unOptionT_mkOptionT :
  forall A (x : m (option A)),
    unOptionT (mkOptionT x) = x.
Proof.
  reflexivity.
Qed.

End OptionT.
End CoqLoad_d7c18e757371.
