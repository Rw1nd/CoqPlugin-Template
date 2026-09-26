(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: submap_with_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dad027aff5fc.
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
Lemma submap_with_unfold :
    forall (F : Reducible.Foldable map (K * V)) (le : V -> V -> bool) (m1 m2 : map),
      @submap_with K V map M F le m1 m2 =
      fold (Foldable:=F)
        (fun k_v (acc : bool) =>
           if acc
           then
             let '(k, v) := k_v in
             match lookup k m2 with
             | None => false
             | Some v' => le v v'
             end
           else false)
        true m1.
  Proof.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_dad027aff5fc.
