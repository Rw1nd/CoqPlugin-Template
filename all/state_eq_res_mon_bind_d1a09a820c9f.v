(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: mon_bind_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d1a09a820c9f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma mon_bind_assoc:
  forall A B C (m: mon A) (f: A -> mon B) (g: B -> mon C) s,
    bind (bind m f) g s = bind m (fun x => bind (f x) g) s.
Proof.
  intros.
  unfold bind.
  destruct (m s) as [x s1 I1].
  destruct (f x s1) as [y s2 I2].
  destruct (g y s2) as [z s3 I3].
  simpl.
  f_equal.
  apply proof_irrelevance.
Qed.

End CoqLoad_d1a09a820c9f.
