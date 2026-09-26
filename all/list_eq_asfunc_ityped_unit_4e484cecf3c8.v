(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Unit_irrelevant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4e484cecf3c8.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Unit_irrelevant :
  forall ps F G,
    @itypeD ps (@Unit ps) F = @itypeD ps (@Unit ps) G.
Proof.
  intros.
  unfold Unit.
  reflexivity.
Qed.

End CoqLoad_4e484cecf3c8.
