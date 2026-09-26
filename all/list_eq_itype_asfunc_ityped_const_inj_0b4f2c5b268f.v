(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b4f2c5b268f.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Inj :
  forall ps (T : Type) F,
    @itypeD ps (@Inj ps T) F = const T.
Proof.
  reflexivity.
Qed.

End CoqLoad_0b4f2c5b268f.
