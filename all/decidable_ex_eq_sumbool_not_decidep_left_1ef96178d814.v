(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_left_implies
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1ef96178d814.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decideP_left_implies (P : Prop) (D : Decidable P) :
  (exists p : P, @decideP P D = left p) -> P.
Proof.
  intros [p _].
  exact p.
Qed.

End CoqLoad_1ef96178d814.
