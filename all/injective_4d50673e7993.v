(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_forall_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4d50673e7993.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_forall_intro
  (A : Type) (P : Prop) (Q : A -> Prop) :
  (forall x : A, P -> Q x) -> Injective P.
Proof.
  intro H.
  refine {| result := forall x : A, Q x |}.
  intro p.
  intro x.
  exact (H x p).
Qed.

End CoqLoad_4d50673e7993.
