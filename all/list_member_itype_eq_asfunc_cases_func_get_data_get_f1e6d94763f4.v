(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f1e6d94763f4.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Get :
  forall ps (RecT : asFunc ps Type) T (m : member T ps) (f : T -> itype ps) k,
    @cases ps RecT (@Get ps T m f) k =
    @get _ _ _ m (fun x => @cases ps RecT (f x) k).
Proof.
  reflexivity.
Qed.

End CoqLoad_f1e6d94763f4.
