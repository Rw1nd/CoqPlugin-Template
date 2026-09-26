(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Inj_irrelevant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2720c753a484.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Inj_irrelevant :
  forall ps (T : Type) F G,
    @itypeD ps (@Inj ps T) F = @itypeD ps (@Inj ps T) G.
Proof.
  reflexivity.
Qed.

End CoqLoad_2720c753a484.
