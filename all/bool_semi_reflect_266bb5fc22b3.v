(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_78_theories_Tactics_Consider.v
   Target lemma: semi_reflect_weaken_prop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_266bb5fc22b3.
Require Import ExtLib.Tactics.Consider.


(* Extracted target lemma. *)
Lemma semi_reflect_weaken_prop :
  forall (P Q : Prop) (b : bool),
    (P -> Q) -> semi_reflect P b -> semi_reflect Q b.
Proof.
  intros P Q b HPQ H.
  destruct H.
  - apply semi_reflect_true.
    apply HPQ.
    assumption.
  - apply semi_reflect_false.
Qed.

End CoqLoad_266bb5fc22b3.
