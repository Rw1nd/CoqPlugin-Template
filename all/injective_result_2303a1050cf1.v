(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_forall_from_instance
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2303a1050cf1.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_forall_from_instance
  (A : Type) (P : Prop) (Q : A -> Prop) (injP : Injective P) :
  (forall x : A, injP.(result) -> Q x) -> Injective P.
Proof.
  intro H.
  refine {| result := forall x : A, Q x |}.
  intro p.
  intro x.
  exact (H x (injP.(injection) p)).
Qed.

End CoqLoad_2303a1050cf1.
