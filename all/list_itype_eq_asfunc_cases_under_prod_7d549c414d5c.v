(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Prod
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d549c414d5c.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Prod :
  forall ps (RecT : asFunc ps Type) (a b : itype ps) k,
    @cases ps RecT (@Prod ps a b) k =
    @cases ps RecT a
      (fun A =>
         @cases ps RecT b (fun B => under _ _ (fun App => App _ A -> App _ (k B)))).
Proof.
  reflexivity.
Qed.

End CoqLoad_7d549c414d5c.
