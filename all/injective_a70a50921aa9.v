(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_pair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a70a50921aa9.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_pair (P : Prop) (inj1 inj2 : Injective P) : Injective P.
Proof.
  refine {| result := inj1.(result) /\ inj2.(result) |}.
  intro p.
  split.
  - exact (inj1.(injection) p).
  - exact (inj2.(injection) p).
Qed.

End CoqLoad_a70a50921aa9.
