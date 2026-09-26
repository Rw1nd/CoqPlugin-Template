(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: NoDup_app_disjoint_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_363770294033.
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


(* Extracted target lemma. *)
Lemma NoDup_app_disjoint_custom :
  forall (l1 l2 : list A),
    NoDup l1 ->
    NoDup l2 ->
    (forall x, In x l1 -> ~ In x l2) ->
    NoDup (l1 ++ l2).
Proof.
  intros l1 l2 H1.
  revert l2.
  induction H1 as [|x l Hnotin Hnd IH]; intros l2 H2 Hdis; simpl.
  - exact H2.
  - constructor.
    + intro Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      * contradiction.
      * apply (Hdis x).
        -- left. reflexivity.
        -- exact Hin.
    + apply IH.
      * exact H2.
      * intros y Hy.
        apply Hdis.
        right. exact Hy.
Qed.

End ListLemmas.
End CoqLoad_363770294033.
