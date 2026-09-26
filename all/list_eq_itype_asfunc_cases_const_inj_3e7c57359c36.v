(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e7c57359c36.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Inj :
  forall ps (RecT : asFunc ps Type) (T : Type) k,
    @cases ps RecT (@Inj ps T) k = k (const T).
Proof.
  reflexivity.
Qed.

End CoqLoad_3e7c57359c36.
