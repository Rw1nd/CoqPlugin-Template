(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: contains_false_iff_lookup_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35e8da23b7fb.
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
Lemma contains_false_iff_lookup_none : forall k (m : map),
    contains k m = false <-> lookup k m = None.
  Proof.
    intros k m.
    unfold contains.
    destruct (lookup k m) as [v0|] eqn:Hlk.
    - split.
      + intro Hc.
        discriminate Hc.
      + intro Hn.
        discriminate Hn.
    - split.
      + intro H.
        reflexivity.
      + intro H.
        reflexivity.
  Qed.

End MapFacts.
End CoqLoad_35e8da23b7fb.
