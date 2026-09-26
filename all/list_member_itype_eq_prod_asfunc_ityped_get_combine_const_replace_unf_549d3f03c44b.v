(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Unf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_549d3f03c44b.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Unf :
  forall ps T (pf : member T ps) (v : T) (i : itype ps) F,
    @itypeD ps (@Unf ps T pf v i) F =
    @get ps _ _ pf
      (fun x =>
         combine prod ps (const (x = v : Type)) (replace pf v (@itypeD ps i F))).
Proof.
  reflexivity.
Qed.

End CoqLoad_549d3f03c44b.
