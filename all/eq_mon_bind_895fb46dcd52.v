(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: bind_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_895fb46dcd52.
From compcert Require Import Coqlib.

From compcert Require Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgen.

Require Import List.

Require Import String.

Require Import FunctionalExtensionality.

Require Import ProofIrrelevance.

Import ListNotations.

Local Open Scope string_scope.

Fixpoint exprlist_length (al : exprlist) : nat :=
  match al with
  | Enil => 0
  | Econs _ tl => S (exprlist_length tl)
  end.


(* Extracted target lemma. *)
Lemma bind_assoc:
  forall (A B C : Type) (m : mon A) (f : A -> mon B) (g : B -> mon C),
    bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  intros.
  apply functional_extensionality_dep; intro s.
  unfold bind.
  destruct (m s) as [msg | a s1 inc1]; simpl.
  - reflexivity.
  - destruct (f a s1) as [msg | b s2 inc2]; simpl.
    + reflexivity.
    + destruct (g b s2) as [msg | c s3 inc3]; simpl.
      * reflexivity.
      * f_equal. apply proof_irrelevance.
Qed.

End CoqLoad_895fb46dcd52.
