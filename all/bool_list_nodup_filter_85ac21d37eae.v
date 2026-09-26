(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: NoDup_filter_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85ac21d37eae.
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

Lemma In_filter_iff_custom :
  forall (f : A -> bool) (x : A) (l : list A),
    In x (filter f l) <-> In x l /\ f x = true.
Proof.
  intros f x l.
  induction l as [|a l IH]; simpl.
  - split; intros H.
    + contradiction.
    + destruct H as [H _]. contradiction.
  - destruct (f a) eqn:Ha.
    + split; intros H.
      * simpl in H. destruct H as [H | H].
        -- subst a. split.
           ++ left. reflexivity.
           ++ exact Ha.
        -- apply IH in H. destruct H as [Hin Hfx]. split.
           ++ right. exact Hin.
           ++ exact Hfx.
      * destruct H as [[H | H] Hfx].
        -- subst a. simpl. left. reflexivity.
        -- simpl. right. apply IH. split; assumption.
    + split; intros H.
      * apply IH in H. destruct H as [Hin Hfx]. split.
        -- right. exact Hin.
        -- exact Hfx.
      * destruct H as [[H | H] Hfx].
        -- subst a. rewrite Ha in Hfx. discriminate.
        -- simpl. apply IH. split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma NoDup_filter_custom :
  forall (f : A -> bool) (l : list A),
    NoDup l ->
    NoDup (filter f l).
Proof.
  intros f l Hnd.
  induction Hnd; simpl.
  - constructor.
  - destruct (f x) eqn:Hx.
    + constructor.
      * intro Hin.
        apply In_filter_iff_custom in Hin.
        tauto.
      * exact IHHnd.
    + exact IHHnd.
Qed.

End ListLemmas.
End CoqLoad_85ac21d37eae.
