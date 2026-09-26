(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: empty_numbering_holds
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70e9a122c908.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma empty_numbering_wf :
  wf_numbering empty_numbering.
Proof.
  constructor.
  - intros e H.
    simpl in H.
    contradiction.
  - intros r v H.
    simpl in H.
    rewrite PTree.gempty in H.
    discriminate.
  - intros r v H.
    unfold empty_numbering in H.
    simpl in H.
    contradiction.
Qed.


(* Extracted target lemma. *)
Lemma empty_numbering_holds :
  forall valu ge sp rs m,
  numbering_holds valu ge sp rs m empty_numbering.
Proof.
  intros valu ge sp rs m.
  constructor.
  - apply empty_numbering_wf.
  - intros eq H.
    simpl in H.
    contradiction.
  - intros r v H.
    simpl in H.
    rewrite PTree.gempty in H.
    discriminate.
Qed.

End CoqLoad_70e9a122c908.
