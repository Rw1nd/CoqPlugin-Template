(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decideP_left_iff_P
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8f1a8da122a.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).

Lemma decideP_left_implies (P : Prop) (D : Decidable P) :
  (exists p : P, @decideP P D = left p) -> P.
Proof.
  intros [p _].
  exact p.
Qed.

Lemma decideP_left_of_P (P : Prop) (D : Decidable P) :
  P -> exists p : P, @decideP P D = left p.
Proof.
  intro Hp.
  destruct (@decideP P D) as [p | np].
  - exists p.
    reflexivity.
  - exfalso.
    apply np.
    exact Hp.
Qed.


(* Extracted target lemma. *)
Lemma decideP_left_iff_P (P : Prop) (D : Decidable P) :
  (exists p : P, @decideP P D = left p) <-> P.
Proof.
  split.
  - apply (@decideP_left_implies P D).
  - apply (@decideP_left_of_P P D).
Qed.

End CoqLoad_a8f1a8da122a.
