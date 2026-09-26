(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: list_in_dec_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dcb04d35111f.
Require Import Coq.Lists.List.

Require Import Coq.PArith.BinPos.

Require Import ExtLib.Structures.Monads.

Require Import ExtLib.Structures.Reducible.

Require Import ExtLib.Data.Graph.Graph.

Require Import ExtLib.Data.Monads.FuelMonad.

Require Import ExtLib.Data.Monads.IdentityMonad.

Require Import ExtLib.Data.List.

Require Import ExtLib.Core.RelDec.

Require Import Coq.NArith.BinNat.

Section DFS_Facts.

Context {V : Type}.

Variable eq_dec : forall x y : V, {x = y} + {x <> y}.

Fixpoint list_in_dec (v : V) (ls : list V) : bool :=
  match ls with
  | nil => false
  | l :: ls => if eq_dec l v then true else list_in_dec v ls
  end.

Lemma list_in_dec_true_iff :
  forall v ls, list_in_dec v ls = true <-> In v ls.
Proof.
  intros v ls.
  induction ls as [| x xs IH].
  - simpl. split; intro H.
    + discriminate H.
    + contradiction.
  - simpl.
    destruct (eq_dec x v) as [Heq | Hneq].
    + split; intro H.
      * left. rewrite Heq. reflexivity.
      * reflexivity.
    + rewrite IH.
      split; intro H.
      * right. exact H.
      * destruct H as [H | H].
        { exfalso. apply Hneq. exact H. }
        { exact H. }
Qed.

Lemma list_in_dec_false_iff :
  forall v ls, list_in_dec v ls = false <-> ~ In v ls.
Proof.
  intros v ls.
  split; intro H.
  - intro Hin.
    pose proof (proj2 (list_in_dec_true_iff v ls) Hin) as Htrue.
    congruence.
  - destruct (list_in_dec v ls) eqn:Hdec.
    + exfalso. apply H.
      apply (proj1 (list_in_dec_true_iff v ls)).
      exact Hdec.
    + reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma list_in_dec_ext :
  forall v l1 l2,
    (In v l1 <-> In v l2) ->
    list_in_dec v l1 = list_in_dec v l2.
Proof.
  intros v l1 l2 Hiff.
  destruct (list_in_dec v l1) eqn:H1;
  destruct (list_in_dec v l2) eqn:H2; try reflexivity.
  - exfalso.
    apply (proj1 (list_in_dec_false_iff v l2)) in H2.
    apply H2.
    apply (proj1 Hiff).
    apply (proj1 (list_in_dec_true_iff v l1)).
    exact H1.
  - exfalso.
    apply (proj1 (list_in_dec_false_iff v l1)) in H1.
    apply H1.
    apply (proj2 Hiff).
    apply (proj1 (list_in_dec_true_iff v l2)).
    exact H2.
Qed.

End DFS_Facts.
End CoqLoad_dcb04d35111f.
