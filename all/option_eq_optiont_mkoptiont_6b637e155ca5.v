(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: mkOptionT_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b637e155ca5.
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
Lemma mkOptionT_inj :
  forall A (x y : m (option A)),
    mkOptionT x = mkOptionT y ->
    x = y.
Proof.
  intros A x y H.
  inversion H.
  reflexivity.
Qed.

End OptionT.
End CoqLoad_6b637e155ca5.
