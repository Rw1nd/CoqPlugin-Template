(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: in_concat_map_iff_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6e7cfeedd3a.
Require Import Coq.Lists.List.

Require Import Coq.Bool.Bool.

Require Import Coq.Arith.Arith.

Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Sorting.Permutation.

Require Import Coq.micromega.Lia.

Import ListNotations.

Set Implicit Arguments.

Class Graph (V G : Type) : Type := {
  verticies : G -> list V;
  successors : G -> V -> list V
}.

Section ListLemmas.

Variable A : Type.

End ListLemmas.

Section ConcatMapLemmas.

Variables A B : Type.

Variable f : A -> list B.


(* Extracted target lemma. *)
Lemma in_concat_map_iff_custom :
  forall (x : B) (l : list A),
    In x (concat (map f l)) <-> exists a, In a l /\ In x (f a).
Proof.
  intros x l.
  induction l as [|a l IH]; simpl.
  - split; intros H.
    + contradiction.
    + destruct H as [a [H _]]. contradiction.
  - split; intros H.
    + apply in_app_or in H.
      destruct H as [H | H].
      * exists a. split.
        -- left. reflexivity.
        -- exact H.
      * apply IH in H.
        destruct H as [b [Hb1 Hb2]].
        exists b. split.
        -- right. exact Hb1.
        -- exact Hb2.
    + destruct H as [b [[Hb | Hb] Hx]].
      * subst b. apply in_or_app. left. exact Hx.
      * apply in_or_app. right. apply IH.
        exists b. split; assumption.
Qed.

End ConcatMapLemmas.
End CoqLoad_b6e7cfeedd3a.
