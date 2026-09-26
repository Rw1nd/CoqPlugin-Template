(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_13_theories_Data_Monads_FuelMonad.v
   Target lemma: FixResult_eq_dec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9648d3e10060.
Require Import ExtLib.Structures.Monads.

Require Import BinPos.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import BinNat.

Require Import FunctionalExtensionality.

Inductive FixResult (T : Type) : Type :=
| Term : T -> FixResult T
| Diverge : FixResult T.

Inductive GFix (T : Type) : Type :=
| mkGFix { runGFix : N -> FixResult T }.

Arguments Term {T} _.

Arguments Diverge {T}.

Arguments mkGFix {T} _.

Definition runGFix {T : Type} (g : GFix T) : N -> FixResult T :=
  match g with
  | mkGFix f => f
  end.


(* Extracted target lemma. *)
Lemma FixResult_eq_dec :
  forall (T : Type),
    (forall x y : T, {x = y} + {x <> y}) ->
    forall r s : FixResult T, {r = s} + {r <> s}.
Proof.
  intros T Heq r s.
  destruct r as [x|], s as [y|].
  - destruct (Heq x y) as [Hxy|Hxy].
    + left. subst. reflexivity.
    + right. intro H. inversion H. contradiction.
  - right. discriminate.
  - right. discriminate.
  - left. reflexivity.
Qed.

End CoqLoad_9648d3e10060.
