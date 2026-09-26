(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_locmap_lessdef_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9f8b5d054ae1.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_locmap_lessdef_refl:
  forall ls,
    locmap_lessdef ls ls.
Proof.
  intros ls l.
  constructor.
Qed.

End CoqLoad_9f8b5d054ae1.
