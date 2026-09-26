(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Unit_eq_Inj_unit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1abf092492e6.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Unit_eq_Inj_unit :
  forall ps, @Unit ps = @Inj ps unit.
Proof.
  intros.
  unfold Unit.
  reflexivity.
Qed.

End CoqLoad_1abf092492e6.
