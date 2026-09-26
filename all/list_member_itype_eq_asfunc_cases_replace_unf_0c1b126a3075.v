(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Unf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c1b126a3075.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Unf :
  forall ps (RecT : asFunc ps Type) T (pf : member T ps) (v : T) (i : itype ps) k,
    @cases ps RecT (@Unf ps T pf v i) k =
    replace pf v (@cases ps RecT i k).
Proof.
  reflexivity.
Qed.

End CoqLoad_0c1b126a3075.
