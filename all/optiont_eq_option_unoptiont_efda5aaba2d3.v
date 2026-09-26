(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_1_theories_Data_Monads_OptionMonad.v
   Target lemma: optionT_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efda5aaba2d3.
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

End OptionT.
End CoqLoad_efda5aaba2d3.
