(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: bind_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e046afd72b9.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma bind_unfold:
  forall A B (x: mon A) (f: A -> mon B) s,
    bind x f s =
    match x s with
    | R vx s2 I1 =>
        match f vx s2 with
        | R vy s3 I2 => R vy s3 (sincr_trans s s2 s3 I1 I2)
        end
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_8e046afd72b9.
