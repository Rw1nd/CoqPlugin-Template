(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_cases_Pi
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c9ca02e20704.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_cases_Pi :
  forall ps (RecT : asFunc ps Type) (t : Type) (f : t -> itype ps) k,
    @cases ps RecT (@Pi ps t f) k =
    @under _ _ (fun App => @sigT t (fun x' => App _ (@cases ps RecT (f x') k))).
Proof.
  reflexivity.
Qed.

End CoqLoad_c9ca02e20704.
