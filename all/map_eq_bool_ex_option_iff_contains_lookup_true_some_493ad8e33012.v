(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_true_iff_lookup_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_493ad8e33012.
Require Import RelationClasses.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Section MapFacts.

Context {K V map : Type}.

Context {R : K -> K -> Prop}.

Context {M : Map K V map}.

Context {MO : MapOk R M}.


(* Extracted target lemma. *)
Lemma contains_true_iff_lookup_some : forall k (m : map),
    contains k m = true <-> exists v, lookup k m = Some v.
  Proof.
    intros k m.
    unfold contains.
    destruct (lookup k m) as [v0|] eqn:Hlk.
    - split.
      + intro H.
        exists v0.
        reflexivity.
      + intro H.
        reflexivity.
    - split.
      + intro Hc.
        discriminate Hc.
      + intros [v0 Hv0].
        discriminate Hv0.
  Qed.

End MapFacts.
End CoqLoad_493ad8e33012.
