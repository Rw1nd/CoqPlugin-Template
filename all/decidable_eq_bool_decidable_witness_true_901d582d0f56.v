(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_complete_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_901d582d0f56.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma decidable_complete_true (P : Prop) (D : Decidable P) :
  P -> @Decidable_witness P D = true.
Proof.
  intro Hp.
  destruct (@Decidable_spec P D) as [_ Hcomplete].
  apply Hcomplete.
  exact Hp.
Qed.

End CoqLoad_901d582d0f56.
