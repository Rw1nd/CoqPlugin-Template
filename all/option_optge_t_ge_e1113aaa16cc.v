(* Source: extracted_lemmas-gpt/compcert/compcert_1_backend_Kildall.v
   Target lemma: optge_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1113aaa16cc.
From compcert Require Import Coqlib.

From compcert Require Import Iteration.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert.backend Require Import Kildall.

From compcert.backend Require Import ValueAnalysis.

Import ValueAnalysis.DS.

Require Import List.


(* Extracted target lemma. *)
Lemma optge_trans :
  (forall x y z, L.ge x y -> L.ge y z -> L.ge x z) ->
  forall a b c, optge a b -> optge b c -> optge a c.
Proof.
  intros Htrans a b c Hab Hbc.
  inversion Hbc; subst.
  - inversion Hab; subst.
    constructor.
    eauto.
  - constructor.
Qed.

End CoqLoad_e1113aaa16cc.
