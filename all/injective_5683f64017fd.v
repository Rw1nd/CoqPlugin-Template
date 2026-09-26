(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_forall_specialize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5683f64017fd.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_forall_specialize
  (A : Type) (P : Prop) (Q : A -> Prop) (t : A) :
  (P -> forall x : A, Q x) -> Injective P.
Proof.
  intro H.
  refine {| result := Q t |}.
  intro p.
  exact ((H p) t).
Qed.

End CoqLoad_5683f64017fd.
