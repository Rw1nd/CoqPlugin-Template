(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Sum
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70d478cc2355.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Sum :
  forall ps (RecT : asFunc ps Type) (a b : itype ps) k,
    @cases ps RecT (@Sum ps a b) k =
    combine prod ps (@cases ps RecT a k) (@cases ps RecT b k).
Proof.
  reflexivity.
Qed.

End CoqLoad_70d478cc2355.
