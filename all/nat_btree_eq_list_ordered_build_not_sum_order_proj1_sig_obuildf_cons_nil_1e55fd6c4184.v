(* Source: extracted_lemmas-gpt/Huffman/Huffman_6_theories_Build.v
   Target lemma: obuildf_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e55fd6c4184.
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

Lemma build_singleton_inv :
  forall {A : Type} {f : A -> nat} (u t : btree A),
    @build A f (u :: nil) t -> t = u.
Proof.
  intros A f u t Hbuild.
  destruct (build_cases (u :: nil) t Hbuild) as [Heq | [l2 [Hstep _]]].
  - inversion Heq; subst; reflexivity.
  - destruct Hstep as [l3 [t1 [t2 [_ [Hperm _]]]]].
    pose proof (Permutation_length Hperm) as Hlen.
    simpl in Hlen.
    inversion Hlen.
Qed.

Lemma obuildf_spec :
  forall {A : Type} {f : A -> nat} (l : list (btree A)) (H : l <> nil)
         (Hord : ordered (sum_order f) l),
    @build A f l (proj1_sig (@obuildf A f l H Hord)).
Proof.
  intros A f l H Hord.
  exact (proj2_sig (@obuildf A f l H Hord)).
Qed.


(* Extracted target lemma. *)
Lemma obuildf_singleton :
  forall {A : Type} {f : A -> nat} (u : btree A) (H : u :: nil <> nil)
         (Hord : ordered (sum_order f) (u :: nil)),
    proj1_sig (@obuildf A f (u :: nil) H Hord) = u.
Proof.
  intros A f u H Hord.
  apply (build_singleton_inv (A := A) (f := f) u
                              (proj1_sig (@obuildf A f (u :: nil) H Hord))).
  apply obuildf_spec.
Qed.

End CoqLoad_1e55fd6c4184.
