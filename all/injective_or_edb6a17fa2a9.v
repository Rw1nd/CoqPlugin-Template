(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_edb6a17fa2a9.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_elim (P Q R : Prop) :
  (P -> R) -> (Q -> R) -> Injective (P \/ Q).
Proof.
  intros HPR HQR.
  refine {| result := R |}.
  intro HPQ.
  destruct HPQ as [p | q].
  - exact (HPR p).
  - exact (HQR q).
Qed.

End CoqLoad_edb6a17fa2a9.
