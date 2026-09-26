(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: build_nil_absurd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe407afe3df7.
From Huffman Require Export OneStep HeightPred CoverMin OrderedCover SubstPred Build.

From Coq Require Import ArithRing Sorting.Permutation.

Lemma build_cases :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (t : btree A),
    @build A f l t ->
    l = t :: nil \/
    exists l2 : list (btree A), one_step f l l2 /\ @build A f l2 t.
Proof.
  intros A f l t Hbuild.
  inversion Hbuild; subst.
  - left; reflexivity.
  - right; exists l2; split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma build_nil_absurd :
  forall {A : Type} {f : A -> nat} (t : btree A),
    ~ @build A f nil t.
Proof.
  intros A f t Hbuild.
  destruct (build_cases nil t Hbuild) as [Heq | [l2 [Hstep _]]].
  - discriminate Heq.
  - destruct Hstep as [l3 [t1 [t2 [_ [Hperm1 _]]]]].
    pose proof (Permutation_length Hperm1) as Hlen.
    simpl in Hlen.
    discriminate Hlen.
Qed.

End CoqLoad_fe407afe3df7.
