(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_39_theories_Data_Graph_GraphAlgos.v
   Target lemma: list_in_dec_cons_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34ded5249f76.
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


(* Extracted target lemma. *)
Lemma list_in_dec_cons_true_iff :
  forall v x xs,
    list_in_dec v (x :: xs) = true <-> x = v \/ list_in_dec v xs = true.
Proof.
  intros v x xs.
  simpl.
  destruct (eq_dec x v) as [Heq | Hneq].
  - split; intro H.
    + left. exact Heq.
    + reflexivity.
  - split; intro H.
    + right. exact H.
    + destruct H as [H | H].
      * exfalso. apply Hneq. exact H.
      * exact H.
Qed.

End DFS_Facts.
End CoqLoad_34ded5249f76.
