(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Get
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eabfcd8c4929.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Get :
  forall ps T (pf : member T ps) (f : T -> itype ps) F,
    @itypeD ps (@Get ps T pf f) F =
    @get ps _ _ pf (fun x => @itypeD ps (f x) F).
Proof.
  reflexivity.
Qed.

End CoqLoad_eabfcd8c4929.
